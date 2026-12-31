#!/usr/bin/env python3
"""Build a selected paper or the complete series with an isolated Tectonic run."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PAPERS = {"I": "I-Geometry", "II": "II-Witnesses", "III": "III-Causality"}
OUTPUT = ROOT
BAD = re.compile(r"Overfull \\[hv]box|Missing character|undefined references|"
                 r"(Citation|Reference).*undefined|multiply defined|Font shape .* undefined|"
                 r"Token not allowed in a PDF string|undefined citations|destination.*same identifier|"
                 r"float.*stuck|floats lost|float too large|there were errors|undefined control sequence|"
                 r"LaTeX Error:|Rerun to get cross-references right", re.I)


def compile_one(key, fetch=False):
    source = 'paper'
    with TemporaryDirectory(prefix="mediation-") as dirname:
        folder = Path(dirname)
        shutil.copyfile(ROOT / "paper" / "series.tex", folder / "series.tex")
        for path in (ROOT / "paper" / PAPERS[key]).iterdir():
            if path.suffix in (".pdf", ".tex", ".bib"):
                shutil.copyfile(path, folder / path.name)
        command = ["tectonic", "--untrusted", "--keep-logs", "--keep-intermediates"]
        if not fetch:
            command.append("--only-cached")
        result = sp.run(command+[source+".tex"], cwd=folder, capture_output=True,
                        text=True, env=dict(os.environ, SOURCE_DATE_EPOCH="1798588800"))
        output = result.stdout + result.stderr
        if result.returncode or re.search(r"errors were issued by (BibTeX|the TeX engine)", output, re.I):
            raise RuntimeError(output[-2500:])
        log = (folder/(source+".log")).read_text(errors="replace")
        issues = [row for row in log.splitlines() if BAD.search(row)]
        if issues:
            raise RuntimeError("Typesetting checks failed\n"+"\n".join(issues))
        aux = (folder/(source+".aux")).read_text()
        if r"\newlabel{LastPage}" not in aux or r"\bibcite" not in aux:
            raise RuntimeError("Incomplete article or missing bibliography")
        # A section number without its appendix letter can point into the main text.
        if key != "I":
            _, _, tail = aux.partition(r"\@writefile{toc}{\appendix")
            entries = re.findall(r"\\contentsline\s*\{(section|subsection)\}"
                                 r"\{\\numberline\s*\{([^}]+)\}", tail)
            section = None
            for kind, number in entries:
                if kind == "section":
                    section = number
                elif not section or not number.startswith(section + "."):
                    raise RuntimeError(f"Ambiguous appendix reference {number} in {key}/{source}")
            letters = "".join(number for kind, number in entries if kind == "section")
            expected = {"II": "ABCDEFGHIJK", "III": "ABCDEFGHIJ"}[key]
            if letters != expected:
                raise RuntimeError(f"Expected appendices {expected} in {key}, found {letters}")
        pdf = (folder/(source+".pdf")).read_bytes()
        if not pdf.startswith(b"%PDF-") or b"%%EOF" not in pdf[-1024:]:
            raise RuntimeError("Not a complete PDF")
        return pdf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("papers", nargs="*", help="I, II or III (all by default)")
    parser.add_argument("--check", action="store_true", help="compare without replacing PDFs")
    parser.add_argument("--fetch", action="store_true", help="allow Tectonic to acquire missing packages")
    args = parser.parse_args()
    ids = args.papers or list(PAPERS)
    if not set(ids) <= set(PAPERS):
        parser.error("Use I, II or III")
    for key in ids:
        out = OUTPUT / f"Gravitational-Mediation-{key}.pdf"
        pdf = compile_one(key, args.fetch)
        if args.check:
            if not out.is_file() or pdf != out.read_bytes():
                raise SystemExit(f"Build differs for {out.name}. Check Tectonic, fonts, and source versions.")
        else:
            OUTPUT.mkdir(parents=True, exist_ok=True)
            out.write_bytes(pdf)
        print("Verified" if args.check else "Built", out.name, len(pdf), hashlib.sha256(pdf).hexdigest())


if __name__ == "__main__":
    main()
