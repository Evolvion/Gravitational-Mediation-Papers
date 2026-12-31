#!/usr/bin/env python3
"""Build a static, local reading guide and a searchable explorer of Lean declarations."""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
from html import escape as esc
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import sys
from urllib.parse import urlsplit, unquote

from catalog import BOOKS, BY_CODE, GROUPS

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "lean"))
import replay

APPENDICES = {"I": "", "II": "ABCDEFGHIJK", "III": "ABCDEFGHIJ"}
DECL = re.compile(r"^(?:@\[[^]]+\]\s+)?(?:theorem|lemma)\s+(\S+)")
KEY = re.compile(r"\b(theorem|lemma|def|structure|namespace|variable|inductive|abbrev|noncomputable|import|end|where|by|have|exact|apply|obtain|let|fun|intro|refine|calc|show)\b")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pdf_data():
    from pypdf import PdfReader

    result = {}
    for book in BOOKS:
        pdf = PdfReader(ROOT / book.pdf)
        require(pdf.metadata.author == "Jan Vorel", book.pdf)
        sections = []

        def collect(outline, level):
            for entry in outline:
                if isinstance(entry, list):
                    collect(entry, level + 1)
                else:
                    page = pdf.get_destination_page_number(entry) + 1
                    title = " ".join(entry.title.split())
                    require(1 <= page <= len(pdf.pages) and title, book.pdf)
                    sections.append([page, level, title])

        collect(pdf.outline, 0)
        result[book.code] = dict(title=pdf.metadata.title, pages=len(pdf.pages), sections=sections,
                                 sha256=sha256((ROOT / book.pdf).read_bytes()).hexdigest())
    return result


def library():
    graph, statements = replay.project()
    modules = {}
    proofs = {}
    for group in GROUPS:
        for module in group.names:
            require(module not in modules, f"Repeated module {module}")
            path = f"lean/Mediation/{module}.lean"
            code = (ROOT / path).read_text()
            names = {}
            namespace = []
            for n, line in enumerate(replay.without_comments(code), 1):
                if line.startswith("namespace "):
                    namespace.append(line.split()[1])
                elif line.startswith("end ") and namespace and line.split()[1] == namespace[-1]:
                    namespace.pop()
                elif match := DECL.match(line):
                    name = ".".join([*namespace, match[1]])
                    require(name not in proofs, f"Duplicate declaration {name}")
                    proofs[name] = (module, n)
                    names[n] = name
            require(not namespace, path)
            if not names:
                require(re.search(r'^(?:noncomputable )?(?:def|abbrev|structure|inductive) ', code, re.M), path)
            modules[module] = (group, path, code, names)
    require(set(graph) == {"Mediation", *("Mediation." + m for m in modules)}, "Source inventory mismatch")
    require(set(proofs) == statements, "Theorem inventory mismatch")
    return modules, proofs


def head(title, section=""):
    def nav(href, label, active):
        current = ' aria-current="page"' if active else ""
        return f'<a href="{href}"{current}>{label}</a>'

    return f'''<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)} · Gravitational Mediation</title>
<link rel="stylesheet" href="guide/main.css">
<script defer src="guide/main.js"></script>
</head>
<body class="{section}"><a href="#main" class="skip">Skip to content</a>
<header><div class="bar"><a class="brand" href="index.html">Gravitational Mediation</a>
<nav aria-label="Series">{nav("index.html#papers", "Papers", section == "reader")}
{nav("lean.html", "Lean proofs", section == "explorer")}
{nav("index.html#checks", "Reproduce", False)}</nav></div></header>'''


def foot():
    return '''<footer><span>Jan Vorel · Preprints of 30 December 2026</span>
<nav><a href="CITATION.bib">BibTeX</a><a href="CITATION.cff">CFF</a>
<a href="SHA256SUMS">PDF checksums</a>
<a href="LICENSE-CC-BY-4.0.md">CC BY 4.0</a><a href="LICENSE">MIT software</a></nav></footer></body></html>
'''


def entry(book, meta):
    return f'''<article class="work" id="book-{book.code}">
<p class="eyebrow">{book.label} <span>·</span> {book.topic}</p>
<h3><a href="{book.page}">{esc(meta["title"])}</a></h3>
<p>{esc(book.summary)}</p>
<div class="actions"><a href="{book.page}">Read with contents</a>
<a href="{book.pdf}">PDF · {meta["pages"]} pp.</a></div>
<a class="result" href="lean.html#Mediation.{book.proof}">{esc(book.finding)} ↗</a></article>'''


def front(data, count):
    papers = "".join(entry(b, data[b.code]) for b in BOOKS)
    pages = {code: {title.split()[0]: p for p, level, title in book["sections"] if level == 0}
             for code, book in data.items()}
    return head("The three preprints", "front") + f'''
<main id="main">
<section class="hero">
<div><p class="eyebrow">Three preprints <span>·</span> 30 December 2026</p>
<h1>Gravitational<br>mediation</h1>
<p class="author"><a href="mailto:jan.vorel@evolvion.com">Jan Vorel</a></p></div>
<div class="intro"><p class="lead">What can two laboratories learn about a shared interaction from the correlations it leaves behind?</p>
<p>The answer depends on how the masses move, what each laboratory can store, and which measurements it can make. Each paper specifies its own experiment.</p>
<a href="#papers">Browse the papers ↓</a></div>
</section>
<section id="papers"><div class="section-head"><h2>The papers</h2><p>Each PDF includes its references and any appendices.</p></div>
<div class="works">{papers}</div></section>
<section class="models"><div class="section-head"><h2>Reading the results</h2></div>
<div class="table-wrap"><table><thead><tr><th>Experiment</th><th>Inputs and operations</th><th>Conditioning and test</th></tr></thead>
<tbody><tr><th><a href="paper-i.html#p{pages["I"]["8"]}">I · Rigid bodies</a></th><td>Separable matter in two equal balls. Each laboratory rotates one body about its centre with fixed branch labels during an exposure.</td><td>The noise record is inaccessible. The test asks when entanglement can arise across the gap.</td></tr>
<tr><th><a href="paper-ii.html#p1">II · One pair</a></th><td>An initially separable qubit pair under dephasing. The laboratories use local drives, filters and messages, keeping one qubit each between interactions.</td><td>Any herald precedes the choice of settings. The tests measure negativity and the CHSH score.</td></tr>
<tr><th><a href="paper-ii.html#p{pages['II']['D']}">II · Control and memory</a></th><td>Appendices D–H examine driven pairs, collective readout and joint filters. A second pair can stay in local memory.</td><td>Compare <a href="lean.html#Mediation.Herald.native_suprema">the one-pair limits</a> with the <a href="paper-ii.html#p{pages['II']['E']}">two-pair circuit</a> and count all attempts.</td></tr>
<tr><th><a href="paper-ii.html#p{pages['II']['I']}">II · Spin measurements</a></th><td>Appendices I–K use four spin averages to constrain phases in individual measurement records.</td><td>Test the <a href="lean.html#Mediation.Fit.positive_region">attainable region</a> under the stated assumptions. The two readout designs are prospective.</td></tr>
<tr><th><a href="paper-iii.html#p1">III · Field probes</a></th><td>Independent probes and a shared field. Each site uses local registers and ancillas to control one displacement and decode the output.</td><td>No messages or postselection. Trusted measurements estimate Bell fidelity.</td></tr>
<tr><th><a href="paper-iii.html#p{pages['III']['F']}">III · Causal contact</a></th><td>Appendices F–J consider a retarded scalar response and the cost of resolving classical records.</td><td>Compare the <a href="paper-iii.html#p{pages['III']['H']}">static and delayed overlaps</a>. A phase alone does not determine the noise.</td></tr></tbody></table></div>
<p class="note">A measured correlation can exclude a specified model. Attributing it to gravity also requires independent control of competing interactions.</p></section>
<section id="checks"><div class="section-head"><h2>Reproduce the results</h2><a href="README.md">Repository guide ↗</a></div>
<div class="works two"><article class="work"><h3><a href="lean.html">Explore {count} Lean results</a></h3>
<p>Inspect the hypotheses and proof of each named theorem or lemma. The guide identifies which physical and analytic steps remain outside the formalization.</p>
<div class="actions"><a href="lean/README.md">Proof scope</a><a href="lean/verification.txt">Audit record</a></div></article>
<article class="work"><h3><a href="checks/README.md">Recheck the calculations</a></h3>
<p>Run the finite certificates, numerical cross-checks and independent typesetting checks. Statistical forecasts are conditional on the assumptions in the papers.</p>
<div class="actions"><a href="verify.py">Verification driver</a><a href="checks/verification.txt">Run log</a><a href="build.py">Build the PDFs</a></div></article></div></section>
</main>''' + foot()


def shortcuts(book, meta):
    """Use actual PDF destinations for the short index above the full contents."""
    letters = APPENDICES[book.code]
    label = "Appendices" if letters else "Sections"
    links = []
    references = ""
    for page, level, title in meta["sections"]:
        if level:
            continue
        key = title.split()[0]
        if title == "References":
            references = f'<a href="#p{page}" data-page="{page}">References</a>'
            continue
        if not (key in set(letters) if letters else key.isdigit()):
            continue
        name = ("Appendix " if letters else "Section ") + title
        links.append(f'<a href="#p{page}" data-page="{page}" title="{esc(name)}" '
                     f'aria-label="{esc(name)}">{esc(key)}</a>')
    return (f'<nav class="shortcuts" aria-label="{label} and references">'
            f'<div><span>{label}</span>{references}</div>{"".join(links)}</nav>')


def reader(book, meta):
    toc = []
    for page, level, text in meta["sections"]:
        toc.append(f'<a href="#p{page}" data-page="{page}" class="level{level}">'
                   f'<span>{esc(text)}</span><b>{page}</b></a>')
    related = ' '.join(f'<a href="{b.page}">{b.label}</a>' for b in BOOKS if b != book)
    title = esc(meta["title"])
    return head(meta["title"], "reader") + f'''
<main id="main" class="read-grid">
<aside aria-label="Paper contents"><p class="eyebrow">{book.label} · {meta["pages"]} pages</p>
<h1>{title}</h1><p class="byline">Jan Vorel · 30 December 2026</p>
<div class="actions"><a data-direct href="{book.pdf}">Open PDF</a>
<a href="paper/{book.source}">TeX source</a></div>
<a class="result" href="lean.html#Mediation.{book.proof}">{esc(book.finding)} ↗</a>
{shortcuts(book, meta)}
<nav class="toc" aria-label="Jump to page">{''.join(toc)}</nav>
<nav class="related" aria-label="Other volumes">{related}</nav></aside>
<div class="viewer">
<div class="viewer-tools"><span id="jump" role="status">Page 1 of {meta["pages"]}</span>
<a data-direct href="{book.pdf}">Open in PDF viewer ↗</a></div>
<div class="fallback" hidden><h2>{esc(book.question)}</h2><p>{esc(book.summary)}</p>
<p>This browser uses a separate PDF viewer. Choose a section in the contents, then open the selected page.</p>
<a data-direct href="{book.pdf}">Open the selected page ↗</a></div>
<iframe title="{title}" data-pages="{meta["pages"]}" data-pdf="{book.pdf}"></iframe>
<noscript><a href="{book.pdf}">Read the complete PDF</a></noscript>
</div></main>''' + foot()


def render_module(tag, info):
    group, path, code, names = info
    book = BY_CODE[group.code]
    lines = []
    depth = 0
    for n, line in enumerate(code.splitlines(), 1):
        comment = depth > 0 or line.lstrip().startswith(("/-", "--"))
        depth += line.count("/-") - line.count("-/")
        token = 'comment' if comment else ('decl' if n in names else 'normal')
        anchor = names.get(n, f"{tag}-L{n}")
        body = esc(line)
        if not comment:
            body = KEY.sub(r'<b>\1</b>', body)
        lines.append(f'<span class="{token}" id="{anchor}"><a href="#{anchor}" aria-label="Line {n}">{n}</a>{body}</span>')
    status = f'{len(names)} named results' if names else 'Definitions and inputs'
    return f'''<section class="source" id="{tag}">
<p class="eyebrow">{group.code} · {tag} · {status}</p>
<h2>{esc(group.title)}</h2><p>{esc(group.result)}</p>
<p class="note">{esc(group.limit)}</p>
<div class="actions"><a href="{book.page}#p{group.page}">{book.label} · p. {group.page}</a>
<a href="{path}">{tag}.lean</a><a href="#overview">Back to proof map</a></div>
<pre tabindex="0" aria-label="Source of {tag}"><code>{''.join(lines)}</code></pre></section>'''


def explorer(modules, proofs):
    navigation = []
    mapping = []
    sources = []
    for g in GROUPS:
        book = BY_CODE[g.code]
        mapping.append(f'<article class="map-entry"><p class="eyebrow"><a href="{book.page}#p{g.page}">'
                       f'{book.label} · p. {g.page}</a></p><h3>{esc(g.title)}</h3><p>{esc(g.result)}</p>'
                       f'<p class="note">{esc(g.limit)}</p><div class="module-links">' +
                       ''.join(f'<a href="#{name}">{name}</a>' for name in g.names) + '</div></article>')
        for name in g.names:
            item = modules[name]
            nav = ''.join(f'<a href="#{full}" title="{full}" data-full="{full}">{full.split(".")[-1]}</a>'
                          for full in item[3].values())
            navigation.append(f'<section class="nav-group" data-book="{g.code}" '
                              f'data-topic="{esc(g.title)}"><a class="module" href="#{name}">'
                              f'<span>{g.code}</span> {name}</a>{nav}</section>')
            sources.append(render_module(name, item))
    return head("Lean proof explorer", "explorer") + f'''
<main id="main" class="proof-grid">
<aside aria-label="Search proofs">
<div class="search-panel"><a class="eyebrow" href="#overview">Proof map</a>
<label for="query">Find a proof</label>
<input id="query" type="search" autocomplete="off" placeholder="Theorem, module or topic">
<div class="filters" role="group" aria-label="Filter by paper">''' + "".join(
        f'<button type="button" aria-pressed="{"true" if field=="All" else "false"}" data-filter="{field}">{field}</button>'
        for field in ("All", "I", "II", "III")) + f'''</div>
<p id="count" aria-live="polite">{len(proofs)} results in {len(modules)} modules</p></div>
<nav id="declarations" aria-label="Theorems and lemmas">{''.join(navigation)}</nav></aside>
<div class="reading">
<section id="overview"><p class="eyebrow">Lean 4 · Formal results</p>
<h1>Proof explorer</h1>
<p class="lead">Inspect the exact assumptions behind each result.</p>
<p>The {len(proofs)} declarations include helper lemmas. Each section describes the scope of a group of modules. Select a module to open the full source or a declaration to jump directly to it.</p>
<div class="actions"><a href="lean/README.md">How to replay</a><a href="lean/verification.txt">Verification record</a>
<a href="lean/Mediation.lean">All imports</a></div>
{''.join(mapping)}</section>{''.join(sources)}</div></main>''' + foot()


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids, self.links = set(), []

    def handle_starttag(self, tag, attrs):
        data = dict(attrs)
        if "id" in data:
            require(data["id"] not in self.ids, f"Duplicate anchor {data['id']}")
            self.ids.add(data["id"])
        for attr in ("href", "src"):
            if attr in data:
                self.links.append(data[attr])


def validate(html, data):
    ids, links = {}, defaultdict(list)
    for name, output in html.items():
        doc = Links()
        doc.feed(output)
        ids[name] = doc.ids
        links[name] = doc.links
    for book in BOOKS:
        ids[book.page].update(f"p{p}" for p in range(1, data[book.code]["pages"] + 1))
    for name, targets in links.items():
        for href in targets:
            p = urlsplit(href)
            if p.scheme == "mailto":
                continue
            target = unquote(p.path or name)
            require(not p.scheme and not p.netloc and (ROOT / target).resolve().is_relative_to(ROOT),
                    f"Nonlocal resource in {name}: {href}")
            require(target in html or (ROOT / target).is_file(), f"{name}: {href}")
            if p.fragment and target in ids:
                require(unquote(p.fragment) in ids[target], f"Broken anchor in {name}: {href}")
    print(f"Checked {len(html)} pages and {sum(map(len, links.values()))} links and resources.")


def validate_record(modules, proofs):
    """Match the recorded run to the actual Lean sources and configuration."""
    directory = ROOT / "lean"
    files = {f"Mediation/{name}.lean" for name in modules}
    files.update(("Mediation.lean", "Audit.lean", "lakefile.toml", "lake-manifest.json",
                  "replay.py", "lean-toolchain"))
    hashes = {name: digest for digest, name in
              (line.split("  ", 1) for line in (directory / "SHA256SUMS").read_text().splitlines())}
    require(set(hashes) == files, "The proof digest inventory has changed")
    for name in files:
        require(sha256((directory / name).read_bytes()).hexdigest() == hashes[name],
                f"Run the audit again and update the recorded hashes for {name}")
    log = (directory / "verification.txt").read_text()
    require(f"Confirmed {len(proofs)} named public theorems and lemmas." in log, "Proof count")
    require(f"Lean kernel replay passed for all {len(modules)+1} project modules." in log,
            "Kernel replay record")
    print(f"Matched {len(files)} Lean source and configuration files to the recorded run.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--bookmarks", action="store_true", help="extract PDF metadata and bookmarks with pypdf")
    args = parser.parse_args()
    outline = HERE / "outlines.json"
    if args.bookmarks:
        data = pdf_data()
        body = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
        if args.check:
            require(body == outline.read_text(), "PDF metadata or bookmarks differ")
        else:
            outline.write_text(body)
    else:
        data = json.loads(outline.read_text())
    require(set(data) == set(BY_CODE) == set(APPENDICES), "Expected one volume per paper")
    for b in BOOKS:
        meta = data[b.code]
        require(sha256((ROOT / b.pdf).read_bytes()).hexdigest() == meta["sha256"], b.pdf)
        titles = [t for _, level, t in meta["sections"] if level == 0]
        letters = "".join(t[0] for t in titles if re.match(r"^[A-Z] ", t))
        require(letters == APPENDICES[b.code], f"Unexpected appendix sequence in {b.pdf}")
        require(titles[-1] == "References" and titles.count("References") == 1, b.pdf)
    if args.check:
        expected = {b.pdf: data[b.code]["sha256"] for b in BOOKS}
        recorded = {name: h for h, name in (line.split("  ", 1)
                    for line in (ROOT / "SHA256SUMS").read_text().splitlines())}
        require(expected == recorded, "Update the PDF checksums")
        require(set(expected) == {p.name for p in ROOT.glob("Gravitational-Mediation-*.pdf")},
                "Expected one PDF per paper")
    modules, proofs = library()
    if args.check:
        validate_record(modules, proofs)
    html = {"index.html": front(data, len(proofs)), "lean.html": explorer(modules, proofs)}
    html.update({b.page: reader(b, data[b.code]) for b in BOOKS})
    validate(html, data)
    for name, source in html.items():
        path = ROOT / name
        if args.check:
            require(path.read_text() == source, f"Regenerate {name}")
        else:
            path.write_text(source)
    print(f"Indexed {len(proofs)} named results across {len(modules)} Lean source modules.")


if __name__ == "__main__":
    main()
