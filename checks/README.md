# Calculation guide

[Series](../README.md) · [Lean scope](../lean/README.md) · [Driver](../verify.py) · [Recorded output](verification.txt)

Run these commands from the repository root with Python assertions enabled. The base suite uses the standard library plus a C++17 compiler with signed 128-bit integers for the Paper II angle calculation. Set `CXX` to an alternative compiler if needed. The numerical suite adds [NumPy and SciPy](../requirements.txt).

```sh
python3 -B verify.py
python3 -B verify.py II
python3 -B verify.py --numerical --pdf
```

The last command checks 52 calculation entry points, then rebuilds all three PDFs in temporary directories. The base run uses 28 of these entry points and a rational-only pass of `spectrum.py`. A full run includes the numerical pass of that script. The driver reports a failed assertion or nonzero process exit. Inspect the scripts to see which lines are bounds and which are estimates.

| Paper | Full run | Where to start |
| --- | ---: | --- |
| I | 9 | [Endpoint intervals and Pascal checks](I-Geometry/verify.py), [centred rotations](I-Geometry/rotations.py), [geometric bounds](review/geometry/certificates.py), [spectrum](spectrum.py) |
| II | 35 | [Bell and control intervals](II-Witnesses/heralded.py), [four-qubit density matrices](II-Witnesses/heralded_diagnostics.py), [threshold](II-Witnesses/threshold.py), [large-noise bound](II-Witnesses/fast_limit.py), [grid](II-Witnesses/grid_limit.py) |
| III | 8 | [Main checks](III-Causality/check.py) including [crossing](III-Causality/crossing.py) and [Fock readout](III-Causality/readout.py), [Gaussian detector](assessment/detector.py), [pulse](review/causality/pulse_certificate.py), [retardation](assessment/shell_certificate.py) |

## Finding a script cited in a paper

The Python and C++ checks distributed with the papers are under `checks/`. Additional calculations are grouped by [assessment](assessment/), [review](review/), [experiment](experiment/) and [discrimination](discrimination/). For example, the unequal-radius test in Paper I is [checks/assessment/probe.py](assessment/probe.py).

The three paper directories are [I-Geometry](I-Geometry/), [II-Witnesses](II-Witnesses/) and [III-Causality](III-Causality/). The top level also holds [the mode checks](modes.py), [the spectrum calculation](spectrum.py), [the jump tests](jumps.py), [control examples](control.py) and [the choice-count calculation](choices.py).

## What establishes a bound

The interval and integer scripts implement the finite calculations referenced in the proofs. For example, [angle_bound.cpp](II-Witnesses/angle_bound.cpp) proposes coefficients in floating point and checks inequalities using integer arithmetic. The [rotation code](I-Geometry/rotations.py) similarly separates trial-vector selection from its certificate tests. Mathematical derivations connecting those tests to the continuum problems remain in the manuscripts.

The [diagnostic circuit](II-Witnesses/heralded_diagnostics.py) uses the full precision of the rational references in [heralded.py](II-Witnesses/heralded.py) for three comparisons. This avoids spending most of the existing absolute tolerance of 10⁻¹² on decimal truncation. The physical equations, acceptance tolerance and reported paper values are unchanged. The independent [Lean circuit proof](../lean/Mediation/Activation.lean) reads no Python output.

The [review](review/) and [assessment](assessment/) folders contain supporting calculations from earlier stages. Weaker intermediate bounds in those scripts have narrower scope than the final results. The [phase comparisons](discrimination/) concern specified alternatives. The [experiment table](experiment/scenarios.csv) and [parameters](experiment/results.json) are prospective calculations. No experimental measurements enter the suite.

## Graphics

The driver compares the LaTeX pictures with their generators. The three vector PDF figures are included as build inputs. [figure.py](III-Causality/figure.py) optionally regenerates the wavefront graphic using Matplotlib and NumPy and overwrites that figure. It is separate from the verification command.
