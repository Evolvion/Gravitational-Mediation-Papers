#!/usr/bin/env python3
"""Replay manuscript calculations, typesetting and the Lean library locally."""
import argparse
import os
from pathlib import Path
import subprocess as sp
import sys

ROOT = Path(__file__).resolve().parent
STANDARD = {
    "I": """I-Geometry/verify review/geometry/certificates review/geometry/checks""",
    "II": """II-Witnesses/certify II-Witnesses/heralded II-Witnesses/threshold
        II-Witnesses/fast_limit II-Witnesses/grid_limit II-Witnesses/moment_grid
        II-Witnesses/finite_paths II-Witnesses/povm II-Witnesses/balanced
        II-Witnesses/jumpbell II-Witnesses/draw review/witnesses/bounds review/witnesses/tails
        review/witnesses/steering assessment/certify_paths assessment/probe
        assessment/certify_drives assessment/profile experiment/design experiment/control
        experiment/intervals experiment/conditional""",
    "III": """III-Causality/check review/causality/pulse_certificate assessment/shell_certificate""",
}
NUMERICAL = {
    "I": "I-Geometry/rotations I-Geometry/rate spectrum modes jumps assessment/multiplet",
    "II": """II-Witnesses/heralded_diagnostics II-Witnesses/moment_dual
        II-Witnesses/threshold_diagnostics II-Witnesses/stress control review/witnesses/review
        review/witnesses/disk_integral assessment/momentum assessment/drive
        assessment/exclusion assessment/profile_check discrimination/check discrimination/channel""",
    "III": """III-Causality/probes choices review/causality/review_checks
        assessment/retarded assessment/detector""",
}


def run(script, *args):
    print(f"\n[{script} {' '.join(map(str, args))}]".replace(" ]", "]"), flush=True)
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
               VECLIB_MAXIMUM_THREADS="1", OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    env.pop("PYTHONOPTIMIZE", None)
    path = ROOT / script
    sp.run([sys.executable, "-B", path.name, *args], cwd=path.parent, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("papers", nargs="*", help="I, II or III (all by default)")
    parser.add_argument("--numerical", action="store_true", help="include numerical diagnostics")
    parser.add_argument("--pdf", action="store_true", help="require byte-identical fresh builds")
    parser.add_argument("--lean", action="store_true", help="also recompile and replay the whole library")
    parser.add_argument("--packages", type=Path, help="path to pinned Lake dependency checkouts")
    parser.add_argument("-j", "--jobs", type=int, default=2, help="parallel Lean compilation jobs")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run with assertions enabled")
    papers = list(dict.fromkeys(args.papers or STANDARD))
    if not set(papers) <= set(STANDARD):
        parser.error("Choose I, II or III")
    if args.packages and not args.lean:
        parser.error("--packages requires --lean")
    print("Python", sys.version.split()[0])
    if args.numerical:
        import numpy
        import scipy
        print("NumPy", numpy.__version__, "SciPy", scipy.__version__)
    count = 0
    for part in papers:
        tasks = STANDARD[part].split()
        if args.numerical:
            tasks.extend(NUMERICAL[part].split())
        for item in tasks:
            run(f"checks/{item}.py")
        count += len(tasks)
        if part == "I" and not args.numerical:
            run("checks/spectrum.py", "--rational")
            count += 1
    print(f"Passed {count} calculation scripts. Numerical searches are diagnostic.")
    if args.pdf:
        run("build.py", "--check", *papers)
    if args.lean:
        options = ["--packages", args.packages.resolve()] if args.packages else []
        run("lean/replay.py", "-j", str(args.jobs), *options)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
