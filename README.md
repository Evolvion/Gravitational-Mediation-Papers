# Gravitational Mediation I–III

**Jan Vorel** · [jan.vorel@evolvion.com](mailto:jan.vorel@evolvion.com) · Preprints of 30 December 2026

[Reading guide](index.html) · [Lean proof explorer](lean.html) · [Proof scope](lean/README.md) · [Calculations](checks/README.md) · [BibTeX](CITATION.bib)

The three papers ask how geometry, quantum memory and local control affect the correlations that two laboratories can extract from an interaction. Their predictions depend on different experimental assumptions.

| Preprint | PDF | Reader | TeX |
| --- | --- | --- | --- |
| I · Sharp entanglement bounds for gravitational mediation in two balls | [22 pp.](Gravitational-Mediation-I.pdf) | [Geometry](paper-i.html) | [Source](paper/I-Geometry/paper.tex) |
| II · Bell tests with two and many paths in gravitational dephasing models | [67 pp.](Gravitational-Mediation-II.pdf) | [Bell tests](paper-ii.html) | [Source](paper/II-Witnesses/paper.tex) |
| III · Extracting entanglement from a shared field with three coherent choices | [36 pp.](Gravitational-Mediation-III.pdf) | [Field probes](paper-iii.html) | [Source](paper/III-Causality/paper.tex) |

Each PDF contains a two-column article and one bibliography. The appendices use a single column and continue the numbering of equations, tables and figures.

- **Paper II** covers [Bell bounds and mass profiles, A–C](paper-ii.html#p11), [control and additional resources, D–H](paper-ii.html#p28), and [spin measurements, I–K](paper-ii.html#p55).
- **Paper III** covers [detectors and sources, A–E](paper-iii.html#p9) and [causal response and classical records, F–J](paper-iii.html#p24).

Open [index.html](index.html) directly in a browser. The readers use the three local PDFs and their bookmarks. Each offers a direct PDF link for browsers without an embedded viewer. The [proof explorer](lean.html) works offline and includes all 2,758 named theorems and lemmas in 426 Lean source modules.

## Main results and their formal status

### I · When can two bodies become entangled?

For two equal balls under Diósi–Penrose dephasing with fixed masses, the paper brackets the critical gap at **2.5834–2.5836% of a radius** for two centred orientations at each site. A third orientation at one site gives **2.9957–2.9960%**. Three at both sites recover the unrestricted value of approximately **3.582433%**.

Lean checks [all six brackets in Table I](lean/Mediation/RigidThresholds.lean) for the harmonic optimization, including the two [unrestricted crossings](lean/Mediation/DistanceThreshold.lean). The [3% comparison](lean.html#Mediation.Harmonic.three_percent) follows from strict inequalities. Eight exact polynomial certificates cover the four constrained upper endpoints, independently of the [angle subdivision in the manuscript](checks/I-Geometry/rotations.py).

**A strengthening in the proof library.** The paper states k₂₂ ≤ k₂₃ < k₃₃. Lean proves [both comparisons are strict](lean.html#Mediation.Harmonic.strict_hierarchy) for every integer p ≥ 1 and every s > 2. This also [strictly orders the crossing distances](lean.html#Mediation.Harmonic.all_targets) at every target in (0,1). The PDF retains the original statement.

The [finite scalar partial-transpose threshold](lean.html#Mediation.Scalar.dp_boundary) and an [explicit entangling input](lean.html#Mediation.Scalar.entangling) are formalized. The reduction from mass densities to harmonic arrays, realization by rotated smooth bodies and the general noncommuting LOCC construction still use the paper’s arguments.

### II · What can a Bell test distinguish?

A single controlled pair under the rate condition in [Paper II](Gravitational-Mediation-II.pdf#page=1) obeys CHSH even after filtering. Two stored pairs with flags compared before the settings permit a violation. In the [eight-reset protocol](paper-ii.html#p44) at overlap 0.999, [Lean verifies](lean.html#Mediation.Circuit.eight_resets) all three strict intervals in the six-coordinate and Bell-label model.

| Quantity | Lower endpoint | Upper endpoint |
| --- | ---: | ---: |
| Acceptance probability | 0.525711 | 0.525712 |
| CHSH on acceptance | 2.011182 | 2.011183 |
| CHSH over all attempts | 2.005878 | 2.005879 |

For one pair, Lean checks the [filter estimate](lean.html#Mediation.Spin.history_chsh), the [numerical constants](lean.html#Mediation.Limits.negativity_constants) and [four sharp suprema](lean.html#Mediation.Herald.native_suprema) for concurrence and negativity. The last theorem uses two explicit assumptions about the allowed states. They lie in the closed convex hull of regular histories and contain the constructed heralded or reset protocols. Extending the result to all controls requires the normal-form argument in [Paper II, Appendix D.2](Gravitational-Mediation-II.pdf#page=29).

For two fixed paths against any finite register, Lean proves [the exact violation criterion](lean.html#Mediation.Overlap.physical_iff) and [strict increase of the required physical overlap](lean.html#Mediation.Overlap.strictly_increasing) as C increases. Here u = C²(k⁻² − 1). For C ≥ 1 the proof library gives [0.14798844 < u★(C)](lean.html#Mediation.Ridge.sharp_lower) and [u★(C) ≤ 1/4](lean.html#Mediation.Planes.upper_quarter).

**The upper endpoint 0.148 has a separate verification status.** The manuscript’s [integer calculation](checks/II-Witnesses/threshold.py) covers 1,200 rectangles. The [recorded run](checks/verification.txt) reports 4,800 corner checks. Lean proves [what a successful finite cover establishes](lean.html#Mediation.Band.from_tree), including the continuous-frequency and tail estimates. The complete finite cover has not been checked by the Lean kernel.

### III · Why do three choices matter?

Lean proves [separability for a field on an arbitrary Hilbert space](lean.html#Mediation.Field.field_obstruction) under the stated positivity and commutation hypotheses, with finite probe registers. Binary controls at either site satisfy the relative-commutation condition. For [three choices](lean.html#Mediation.Probe.entangled), one [exact example](lean.html#Mediation.Probe.concrete_detection) yields a normalized entangled output with Bell-fidelity excess of at least **1/3000**, including the reset branches.

For the specified matched inputs, the [ratio of the decoded three-by-four and three-by-three signals](lean.html#Mediation.RingProbe.channel_doubling) tends to two. Lean also verifies the [sharp fixed-choice limit](lean.html#Mediation.Displacement.fixed_choices) for pure squeezed inputs. Extending that upper bound to general noisy Gaussian inputs requires a separate mixture argument. Neither the mathematical proof nor the numerical examples establish an experimental origin for the field correlations.

## Reproduction

The following commands run from the repository root. See the [calculation guide](checks/README.md) for individual scripts and the [proof guide](lean/README.md) for dependency preparation and the audit procedure.

```sh
python3 -B verify.py
python3 -B verify.py --numerical --pdf
python3 -B guide/generate.py --check
cd lean
python3 -B replay.py -j 4
```

- **Calculations.** The full run executes 52 entry points. It uses Python, a C++17 compiler supporting signed 128-bit integers and the [numerical packages](requirements.txt). The [recorded output](checks/verification.txt) includes the independent numerical diagnostics. The [directory map](checks/README.md#finding-a-script-cited-in-a-paper) locates the scripts cited in the preprints under `checks/`.
- **PDFs.** [build.py](build.py) uses cached Tectonic packages by default. With a matching cache, `python3 -B build.py --check` compares a fresh build byte for byte without replacing the PDFs. The recorded build used Tectonic 0.17.0. The optional `--fetch` flag allows Tectonic to acquire missing packages. [SHA256SUMS](SHA256SUMS) lists the three PDF digests.
- **Formal proofs.** The [kernel replay](lean/verification.txt) used Lean 4.35.0-rc3 on macOS arm64 with nine pinned dependency checkouts. To combine all checks, run `python3 -B verify.py --numerical --pdf --lean --packages /path/to/.lake/packages -j 3`. The library is a partial formalization. The [scope table](lean/README.md#scope-by-manuscript) distinguishes proved conclusions from analytic inputs.
- **Readers.** [guide/generate.py](guide/generate.py) indexes Lean declarations and checks local links, anchors and PDF digests. After a PDF changes, use `python3 -B guide/generate.py --bookmarks` with pypdf to rebuild the local contents lists. No web server is required.

## Citation and licence

Cite the relevant preprint using [BibTeX](CITATION.bib). Identify the commit for code or proofs. The [citation metadata](CITATION.cff) describes this companion project. These are theoretical and computational results. No experimental data were collected.

The three papers, their LaTeX sources, original figures and explanatory guide text are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.md). The [MIT licence](LICENSE) covers the guide software, build and verification scripts, numerical certificates and Lean proofs. Third-party material retains its own terms.
