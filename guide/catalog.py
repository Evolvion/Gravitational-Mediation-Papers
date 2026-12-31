"""Cross-references between the printed series and the formal library."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Book:
    code: str
    label: str
    slug: str
    topic: str
    source: str
    question: str
    summary: str
    proof: str
    finding: str

    @property
    def pdf(self):
        return f"Gravitational-Mediation-{self.code}.pdf"

    @property
    def page(self):
        return self.slug + ".html"


BOOKS = [
    Book("I", "Paper I", "paper-i", "Geometry", "I-Geometry/paper.tex",
         "How much space can separate the two bodies?",
         "At a gap of 3% of a radius, the model rules out two centred orientations at either site. "
         "Three per site can suffice when first moments may change.",
         "Harmonic.three_percent", "The 3% threshold comparison"),
    Book("II", "Paper II", "paper-ii", "Bell tests", "II-Witnesses/paper.tex",
         "Which measurements reveal a Bell violation?",
         "The one-pair bound survives local filtering. Two stored pairs with a joint flag can exceed "
         "the CHSH limit even when every failed attempt counts.",
         "Overlap.physical_iff", "The raw overlap threshold"),
    Book("III", "Paper III", "paper-iii", "Field probes", "III-Causality/paper.tex",
         "How many choices let probes extract entanglement?",
         "Binary control at either site leaves the probes separable. Three coherent choices can give "
         "positive Bell-fidelity excess under a condition on the field moments.",
         "Field.field_obstruction", "The binary-control obstruction"),
]
BY_CODE = {book.code: book for book in BOOKS}


@dataclass(frozen=True)
class Group:
    code: str
    page: int
    title: str
    modules: str
    result: str
    limit: str

    @property
    def names(self):
        return self.modules.split()


GROUPS = [
    Group("I", 2, "The scalar noise test", "Geometry",
          "The complex two-coordinate form is positive exactly under the rate-product test, including zero diagonals. A second test treats adjustable diagonal corrections.",
          "Deriving the generator from a physical model is a separate step."),
    Group("I", 4, "Infinite sums and critical gaps", "Secular Series Distance Endpoints",
          "Weighted quadratic forms with zero or one extra moment constraint reduce to convergent sums. Directed integer bounds certify both endpoints for each of the two unrestricted crossings.",
          "The harmonic diagonalization and sharp crossings are formalized below. The exterior-potential reduction remains in the paper."),
    Group("I", 4, "Diagonalization of every angular block", "Hardy Mobius Sector Pascal AngularFactor",
          "A weighted Möbius map extends by density to an isometry on real ℓ². It diagonalizes the factorial blocks with eigenvalues u^(2j+2m+1).",
          "The proof begins with the factorial interaction law. The gravitational potential calculation that produces it is in Paper I."),
    Group("I", 4, "From the infinite matrix to the two scalar tests", "MomentRows Compression FiniteRows Rayleigh GapCurve DistanceThreshold",
          "A finite-test supremum gives the compressed norm. The mass and mass-plus-centre crossings are unique and lie strictly inside the printed twelve-decimal brackets.",
          "For p = 1 or 2 the constraints reduce to explicit one- and two-row tests on harmonic amplitudes."),
    Group("I", 5, "Compactness, simplicity and contact", "Contact CompactBlock PascalNorm PascalPeak",
          "The top eigenvalue of each compressed positive Pascal matrix is simple and has a strictly positive eigenvector. The norm tends to one at contact and to zero at infinity.",
          "Contact is a one-sided limit. The separated-body operator is used only for s > 2."),
    Group("I", 8, "Conditional positivity of the kernel", "Schur KernelBoundary BranchSpan",
          "The centered exponential of a finite Hermitian array is positive at all nonnegative times exactly when its quadratic form is nonnegative on zero-sum vectors. A negative direction persists at all sufficiently short positive times.",
          "This treats finite diagonal branch laws. The rebasing argument allows repeated labels and singular forms."),
    Group("I", 9, "From a product input to entanglement", "Bipartite ScalarChannel NPT",
          "For nonconstant finite lists, the scalar channel preserves positive partial transpose exactly on the safe side. On the other side the uniform product input becomes entangled. The DP threshold is κ² = 1/2.",
          "Positive partial transpose alone does not establish separability in arbitrary dimension. The general noncommuting LOCC construction remains in the paper."),
    Group("I", 11, "Two and three orientations", "Rotations",
          "The range of the sum of two rotation differences is the orthogonal complement of the joint fixed space in finite dimension. One common pattern suffices. Two-sided trial vectors reduce to the diagonal optimum.",
          "The physical rotation representation and thin-layer realization remain in the paper."),
    Group("I", 11, "All angular orders and the free partner", "Damping Zonal ZonalGap Multipoles OrientationLoss Orientation SectorTrial",
          "A common norm bound controls every sine and cosine block. The two-constrained-probe optimum reduces to a diagonal test. Removing one constraint enlarges the admissible class.",
          "The arrays range over finite degree supports with no fixed upper cutoff. The axes are abstract until the Legendre construction."),
    Group("I", 11, "Unique crossings for all target levels", "OrientationScale OrientationRegularity OrientationThreshold",
          "Scaling the separation gives continuity and strict decrease. A trial confined to one order gives the contact limit. Each interior target has a unique crossing.",
          "The result concerns the supremum. Attainment by a specific smooth mass distribution requires the realization argument."),
    Group("I", 11, "Why the first inequality is strict", "MultipoleSplit Horizontal Homogeneous DipoleBarrier ConeGap AxialSlice Partner StrictOrientations",
          "A horizontal trial beats the nonaxial norm. A uniform gap on the positive axial cone and a rescaled free partner prove strict improvement when the second constraint is removed.",
          "The argument uses a horizontal axis and the zonal recurrence. This strengthens the weak first comparison printed in the paper."),
    Group("I", 11, "The complete orientation hierarchy", "LegendreRows LegendreNorm PhysicalAxes",
          "The normalized Legendre coefficients supply the requisite axes. For every integer p ≥ 1 and every s > 2, k₂₂ < k₂₃ < k₃₃ = κ. The three crossing distances are strictly ordered at every target in (0,1).",
          "The result is for the harmonic optimization. Passing to actual rotated bodies, the thin-layer limit and the physical noise model remain separate."),
    Group("I", 12, "All-axis upper certificates", "ArcCertificate",
          "One negative vector suffices for the restricted form bound. An interval of angular width at most 2H with second derivative at least −40M costs at most 20MH² in interpolation error.",
          "This is the interpolation approach in the manuscript. A second proof below verifies the full harmonic upper bounds by polynomials."),
    Group("I", 12, "Four lower bounds by explicit trials", "OrientationInteger TrialScale TrialWeights TrialProjection TrialScore TrialLower TrialMass22 TrialMass23 TrialMoment22 TrialMoment23 OrientationEndpoints",
          "Four finite integer trials give strict lower endpoint inequalities. Projection onto the allowed subspace uses the exact normalized axis. A subset of the nonnegative modal terms suffices.",
          "The finite trials need not maximize the infinite problem."),
    Group("I", 12, "Eight integer polynomial certificates", "Packed PackedProof Digits PolynomialBudget ArcMass22Low ArcMass22High ArcMass23Low ArcMass23High ArcMoment22Low ArcMoment22High ArcMoment23Low ArcMoment23High",
          "A radix and an absolute coefficient bound certify the sign of a polynomial on a half-line. Lean evaluates the two concrete certificates for each constrained upper endpoint.",
          "The encoded coefficients are proposed witnesses. Their validity follows from the integer tests and the analytic interpretation below."),
    Group("I", 12, "Control of all omitted modes", "ArcGrid ArcRates ArcSquare ArcRows ArcCharge ArcBound ArcPole ArcReflection",
          "Completing a square removes the exceptional mode. A uniform tail bound, summation over all angular orders, the pole case and reflection account for the whole operator.",
          "The multipliers must have the stated support and zero pairing. The next group constructs them."),
    Group("I", 12, "From the certificates to Table I", "ArcSeries ArcExact ArcForbidden ArcNorm ArcLegendre ArcProjection ArcEntries ArcScaling ArcPolynomial ArcCover ArcUpper RigidThresholds",
          "The rational row recurrence is the exact isometric transform. Clearing denominators identifies the signed polynomial with the spectral cost. Two intervals per upper endpoint suffice. All six threshold brackets and the 3% comparison follow.",
          "This proof is independent of the angle subdivision used by rotations.py. The physical interpretation uses the reduction in the paper."),
    Group("II", 4, "Two paths against three", "BellBound BellMatrix Bell BellTools",
          "An explicit normalized input, binary observables and the complex multiplier give a score above 2.03057 in the stated region. The code also checks a conditional Fourier margin at u ≤ 0.147.",
          "The finite Fourier construction is formalized separately. Physical implementation of the path coordinates is a separate problem."),
    Group("II", 7, "Gaussian noise and local phases", "PhaseAverage RawPaths NoiseOrder",
          "A Gaussian characteristic function implements additional damping as an average over local phases. A finite raw violation survives lowering either C or D = u/C, allowing a different separable input.",
          "Coordinates can be freely rescaled. The proof concerns the scalar law with two coordinate values at Alice and arbitrary finite local multiplicities."),
    Group("II", 7, "The physical threshold increases", "BinaryEffects PPTBell RawExclusion RawWitness ThresholdOrder",
          "Positive partial transpose bounds CHSH for arbitrary finite binary effects. A two-by-three witness at D = 0 and exclusion at u ≥ 1 give a nondegenerate cut. The raw law violates exactly for k above k★(C), which increases strictly on C ≥ 1.",
          "This proof is independent of the narrow numerical endpoint bracket. It does not imply monotonicity of u★ itself."),
    Group("II", 14, "A finite winning experiment at the lower endpoint", "RidgeInteger RidgeMass RidgeBins RidgeEdges RidgeFocus RidgeFold RidgeFrame RidgeGaussian RidgeLimit RidgeMeter RidgeProjection RidgeQuadratic RidgeRaw RidgeReflection RidgeScore RidgeSensor RidgeTags RidgeTail RidgeThreshold",
          "An integer calculation with controlled Gaussian error gives a finite two-by-4J run above CHSH 2 at u = 0.14798844 for every C > 0. Openness gives the strict lower endpoint for C ≥ 1.",
          "The proof gives existence of a finite J. The explicit register count and the special C = 1 refinement in the paper require their own estimates."),
    Group("II", 11, "One controlled pair", "Controls MovingFrame SpinFilter Invariant",
          "The frozen Pauli equation gives the signed flux bound by a common median. Right derivatives control continuous segments. Finite histories, live product filters and mixtures obey the spin CHSH bound.",
          "Each segment supplies the normal frame, its derivative and rate hypotheses. Constructing it, handling singular limits and extending to all instruments requires the analytic argument."),
    Group("II", 16, "Bounds used in the many-path exclusion", "Exclusion ExclusionRates",
          "Checks scalar extension estimates, contour constants, tilt, a Gram inequality, determinant bounds and the last CHSH step under their displayed hypotheses.",
          "Several estimates use the earlier u ≥ 1/5 range. The new lower bound and the remaining finite verification for the upper bound are listed separately."),
    Group("II", 16, "Short interaction times", "TwinAmplitude TwinAncilla TwinBound TwinCommuting TwinExtension TwinMarginal TwinOverlap TwinProfile TwinRates TwinUpper TwinWeights",
          "A symmetric extension rules out violations when h ≤ 5/3 and u ≥ 0.1475. An independent coarse exclusion holds at all times.",
          "This reduces the upper-endpoint problem to longer interactions."),
    Group("II", 17, "Orthogonal spin axes and Gaussian orbits", "PlaneAxes PlaneBridge PlaneColumns PlaneCompress PlaneDensity PlaneDeterminant PlaneEnergy PlaneExtremal PlaneInterference PlaneKernel PlaneLaw PlaneMixture PlanePure PlaneShape PlaneSpin PlaneWave PlaneWeights",
          "A Gaussian orbit and the two-axis reduction give sufficient tests for all finite binary measurements. The analysis includes degenerate choices and general input populations.",
          "The model has two coordinate values at Alice. Bob has an arbitrary finite register."),
    Group("II", 17, "Long times, population imbalance and a global bound", "PlaneFold PlaneLong PlaneLongRate PlaneQuarter PlaneSech PlaneUnequal PlaneUniversal",
          "The long-time argument applies from h = 25 at u ≥ 0.147988. A separate estimate handles highly unequal populations. A global bound gives u★(C) ≤ 1/4 for C ≥ 1.",
          "The tighter 0.148 ceiling also needs the compact part of parameter space."),
    Group("II", 18, "Interpolation inside each rectangle", "CellScore CellTangent CellChord CellIntegral CellInteraction CellPopulation CellRectangle",
          "A population chord and a boosted visibility transfer the corner estimates to interior populations. The interaction interpolation cost is 3/8 times the squared relative interval width.",
          "Both endpoints of both coordinates must pass the strengthened tests."),
    Group("II", 18, "From an integral to common-offset samples", "CellJet CellTaylor CellCubic CellStencil CellLocal CellFinite CellTail CellWeights CellSpline CellOffset CellThreshold",
          "Positive cubic spline weights with checked rounding and tail conditions approximate the Gaussian. The explicit error is at most 5h²/n⁴ + 10⁻¹².",
          "The cutoff and rounding hypotheses are proved for the executable node rule below."),
    Group("II", 18, "How the finite cover implies the raw bound", "CellSpin CellPair CellAverage CellChecked CellTile CellReverse CellRaw CellPartition PlaneCheck",
          "Positive two-axis tests certify each quadrature. Reversing the axes handles the population order. The recursive partition rules imply full coverage of the middle interval.",
          "This theorem takes a valid partition as input. It does not assert that every proposed partition passes."),
    Group("II", 18, "The scalar lattice test", "ScalarLattice ScalarSignal ScalarColumns ScalarSum ScalarAverage ScalarEnergy ScalarChecked",
          "The scalar Gram bounds split into a constant term and two harmonic arrays. The stated uniform Fourier bounds suffice for the full two-axis corner inequality.",
          "The positive metric can be chosen freely subject to the displayed normalization."),
    Group("II", 21, "The scalar integer test", "ScalarData ScalarQuot ScalarNormalize ScalarCeil ScalarFloor ScalarEnvelope ScalarReady ScalarBuild ScalarBoost ScalarVerify",
          "The integer arrays, signed floor division, visibility enclosure and the rational frequency test imply the real corner condition.",
          "The iteration constructs a candidate metric. The proof uses the actual inequalities at the selected weights."),
    Group("II", 19, "The three-column matrix test", "TripleFrame TripleBudget TripleChecked TripleCover TripleDefect TripleDirection TripleEliminate TripleEnergy TripleEstimates TripleGram TripleIntegration TripleLoss TripleMetric TripleOperator TriplePair TripleSettings TripleSignal TripleSites TripleVisibility",
          "The two-edge projection and the matrix Gram inequality yield a sufficient criterion for a corner. The oscillatory cost is charged in both transverse directions.",
          "Active triples must meet positivity, coverage and margin conditions. Empty blocks are allowed."),
    Group("II", 21, "The matrix integer test", "TripleAccumulation TripleBatch TripleCycle TripleDecision TripleNat TriplePrimitive TripleReal TripleRoot TripleRound TripleRoundLower TripleRoundUpper TripleScale TripleVerify",
          "Integer sums and a square-root enclosure bound the matrix terms. The single-pass computation equals the individual sums. Acceptance implies the real test.",
          "Each batch requires a checked array length, cutoff, coverage and coherence interval."),
    Group("II", 21, "Validation at every frequency", "OffsetPrimitive OffsetTransform OffsetPolynomial OffsetSpectrum OffsetTail OffsetChord OffsetInterpolation OffsetTaylor OffsetPhase OffsetInteger OffsetHorner OffsetEndpoint OffsetBound OffsetCheck OffsetScan OffsetFourier",
          "The transform of the common-offset spline controls aliases. Difference bounds, integer polynomial evaluation and interpolation prove that a successful finite scan covers every frequency above the cutoff.",
          "The checker uses 10²⁴ integer units and a maximum length of 16,384 per array. The proofs account for rounding."),
    Group("II", 22, "Rounding and coverage of the input lattice", "BandNodes BandTaylor BandPower BandHeight BandGaussian BandFast BandWeights BandLine BandMetric BandChoice BandCoverage BandVisibility",
          "An independently rounded midpoint rule has error at most 10⁻¹⁸ per coefficient on the guarded grid. The metric construction, mass accounting and visibility enclosure provide the remaining corner inputs.",
          "The input guards are exact rational inequalities. A guarded line still needs the two-axis test."),
    Group("II", 22, "What remains for the upper endpoint", "BandCorner BandBox BandTree BandEvidence BandLink BandThreshold",
          "The Boolean verifier implies the raw CHSH exclusion, the u★ bracket and the physical overlap bracket if a complete tree passes. Neighbouring cells can share a stronger corner proof.",
          "The full finite tree has not been evaluated by the Lean kernel. The numerical interval in the manuscript relies on the separate reproducible threshold.py calculation."),
    Group("II", 29, "Two sharp constants", "AtanhGrid Limits GainIntegral",
          "The defining integral equals the closed logarithmic expression. Directed integer sums and analytic remainders enclose both negativity constants. The barrier inequality implies the terminal ceiling.",
          "This integral calculation uses a barrier hypothesis. The following modules give the barrier proof and matching protocols for specified histories."),
    Group("II", 33, "Concurrence, negativity and retries", "HeraldBell HeraldObserve HeraldReset HeraldSharp",
          "The score formulas and retry construction give four sharp least upper bounds in the stated normalized model.",
          "The next two groups connect the normalized description to physical matrices."),
    Group("II", 30, "The two control barriers", "HeraldBlocks HeraldStrip HeraldMedian HeraldPath HeraldShape HeraldPlus HeraldMinus HeraldSign HeraldFullBlocks HeraldSlope HeraldIntegral HeraldCeiling",
          "The median flux inequalities, both signs of the full-rank barrier and integration along the allowed histories yield the two ceilings.",
          "The differential hypotheses describe regular Bell-coordinate histories. The general reduction to such histories is an analytic input."),
    Group("II", 30, "The full-rank barrier", "Gain",
          "A Bernstein expansion with algebraic coefficients proves nonnegativity of the minus-block polynomial over the whole unit square.",
          "This is one sign test in the barrier proof. It does not by itself control every trajectory."),
    Group("II", 32, "Singular outputs and mixtures", "HeraldSingular HeraldSpectrum HeraldMixture",
          "The determinant bound survives closure and mixing. A positive excess over the rank-deficient ceiling forces a quantitative positive lower bound on the smallest eigenvalue.",
          "The bounds are given in terms of the two normalization constants s₃ and s₄."),
    Group("II", 33, "Approaching the two endpoints", "HeraldPulse HeraldContinuous HeraldFirst HeraldTriplet HeraldSecond HeraldTilt HeraldAxial HeraldTargets",
          "Explicit finite pulse sequences approach the limiting triplet and axial points, establishing the necessary lower bounds.",
          "Approaching a least upper bound does not require attaining it in finite time."),
    Group("II", 33, "Local instruments and the bare interaction", "HeraldFilter HeraldPauli HeraldConjugate HeraldCovariance HeraldImplement HeraldTwirl HeraldRun HeraldInstrument HeraldTensor HeraldGenerator HeraldEvolve HeraldKraus HeraldBranch HeraldProtocol HeraldIndex HeraldPhysical",
          "Two-qubit propagation has an explicit three-operator Kraus representation. The filters, twirl, success probabilities, failed branches and finite reset histories realize the two endpoint limits.",
          "The comparison with a larger control class requires that it admit the specified heralded or reset protocols."),
    Group("II", 29, "Sharp suprema on two-qubit matrices", "HeraldAmplitude HeraldMagnitude HeraldCorrection HeraldNegative HeraldBellNeg HeraldRoof HeraldWeighted HeraldCore HeraldFiltered HeraldSeparable HeraldHull HeraldNative",
          "Convex-roof concurrence and spectral negativity have the stated least upper bounds on all outputs and on the determinant-zero subset. The proof includes separable inputs and closure of the ensemble graph.",
          "The allowed states must belong to the closed convex hull of regular histories and contain the constructed protocol family. The general normal-form reduction remains a hypothesis."),
    Group("II", 44, "Thirteen quarter intervals", "BellDynamics QuarterStep ExactRounds RationalReplay Thirteen",
          "Exact integer recurrences evaluate a degree-40 approximation for eight resets and five free intervals. The accumulated error relative to the real matrix exponential is at most 10⁻²⁹ per coordinate.",
          "The six-coordinate equation and reset rule are the starting model. Their physical reduction can be checked against the separate density-matrix calculation."),
    Group("II", 44, "Counting all attempts", "Activation",
          "The Bell-label parity calculation encloses acceptance, success score and all-attempt score at k = 0.999. The latter lies strictly between 2.005878 and 2.005879.",
          "The gate is modeled on Bell labels and the readout uses the specified score formula. Failure outputs score two and the flag precedes the settings."),
    Group("II", 55, "What four averages constrain", "Record Projection",
          "Finite record composition, invariant phases, pure-state contractions and finite ensemble bounds give sharp scalar tests.",
          "The class of physical records, extension to integrals and trusted calibration remain assumptions."),
    Group("II", 56, "Positive and signed records", "Gauge Fit Regions Completion",
          "Gauge coordinates, support restrictions, exact regions in squared factors and double-flip identities cover sparse data and several stability estimates.",
          "Realizing the factors by angles, normalized states and complete physical instruments is separate."),
    Group("II", 63, "Readout, error and cancellation", "Readout Decision Echo",
          "The clipped-disk bound, conditional readout, masked ensembles, finite-tree binomial domination and seventh-power cancellation are checked under their specified assumptions.",
          "The force law, channel interpretation, calibration bounds, tail computations and timing forecasts remain external."),
    Group("III", 1, "Why two choices cannot work", "JointPhases PartialTrace Binary Witness",
          "A commuting family of relative unitaries admits a joint phase basis. The partial trace yields an explicit separable sum. Binary controls always satisfy the condition. Positive local linear decoders preserve the bound on Bell fidelity.",
          "This proof uses a finite field space. The Hilbert-space extension below uses cyclic approximations."),
    Group("III", 1, "An arbitrary Hilbert space for the field", "CompactProducts SeparableClosure FieldFunctional PhaseShifts ShiftBox BoxLimit InfiniteField TwoProbes FieldProtocol",
          "Cyclic shifts approximate the field correlations. Closure of the finite-probe separable cone gives separability for positive field functionals, commuting operations across labs and commuting relative operations at one site. Binary control suffices.",
          "The probe registers are finite. The ordered binary-last case is also proved directly without a cross-laboratory commutation assumption."),
    Group("III", 2, "The three-choice witness", "FourierProbe WitnessWeights ProbeSlope ProbeGram",
          "Fourier characters on two three-element registers give exactly 72 off-diagonal weights with squared sum one. The ordered moments determine the witness slope and the sign of the real exponent.",
          "The inputs are a positive moment matrix and a cross-laboratory commutation identity."),
    Group("III", 2, "A finite-strength detector", "Remainder Detector GaussianState ProbeDecoder ThreeChoices ProbeExample",
          "The Gaussian matrix is positive with trace one. The Fourier transform and all four reset outcomes give a normalized entangled output for a positive gap and sufficiently small squared coupling. One exact example has excess at least 1/3000.",
          "The Gaussian branch formula is the starting law. The proof does not derive a field spectrum or identify gravity as the cause. The non-Gaussian limit is separate."),
    Group("III", 4, "Squeezed inputs and the response bound", "FockBasis FockBell FockChannel FockUpper Squeezed SqueezedScore SqueezedState ResponseEnvelope",
          "Positive normalized states follow from finite completely positive truncations. The analysis controls basis rotation and the tail through an explicit 16q³ bound.",
          "The sharp upper estimate here is expressed in local response coefficients. Later modules prove the needed uniform estimates."),
    Group("III", 11, "Explicit decoded ring experiments", "Polygon PolygonLimit PolygonReset PolygonSignal PolygonState PolygonTest PolygonVacuum ExponentialScale MatchedRing MatchedLimit FixedRings ThreeFour",
          "The all-outcome Fourier and reset channel is normalized. For matched inputs the decoded three-by-four signal divided by the three-by-three signal tends to two under the specified smallness assumptions.",
          "The comparison is between two explicit channels with the same input. It does not bound an unrestricted second laboratory."),
    Group("III", 13, "Optimizing the leading terms", "Choices",
          "The leading scalar objective is optimized for general fixed choice counts. With three against four choices the ratio to three against three tends to two when d/p tends to zero.",
          "The decoded-channel comparison and the uniform pure-input estimates are formalized separately."),
    Group("III", 13, "Uniform local response estimates", "KrylovBasis KrylovClosure KrylovCut KrylovLaw KrylovLeading KrylovMoments KrylovPaths KrylovPhoton KrylovReduction KrylovResponse KrylovWords ClusterDetector ClusterMask ClusterProjection ClusterRemoval ClusterSeparation ClusterSum DetectorLaw DetectorUpper",
          "Separating clusters by their gaps and projecting the moments gives a uniform local bound, including repeated, unused, unbounded and coalescing locations.",
          "The choice count is fixed. The estimate permits locations, masks and decoders to change along the limit."),
    Group("III", 13, "The sharp fixed-choice limit", "DisplacementBasis DisplacementCenter DisplacementChannel DisplacementFloor DisplacementKernel DisplacementLadder DisplacementMirror DisplacementOptimal DisplacementOutput DisplacementRing DisplacementTransfer DisplacementUpper DisplacementVacuum",
          "The constructed displacement channels and a matching pair of conjugate rings give the exact normalized supremum limit (N−2)/(N−1) for every fixed N ≥ 3 on pure squeezed inputs. The upper bound allows the closed convex hull.",
          "Extending this upper bound to general noisy Gaussian inputs needs the separate displacement-mixture argument in the paper."),
    Group("III", 27, "The cost of classical records", "Causal",
          "The Gaussian row identity, the phase bound and its saturating strengths are proved for a finite set of resolved records.",
          "The physical measurement and feedback instrument is an input to the calculation."),
    Group("III", 32, "The scalar wavefront bound", "Wavefront",
          "Rational Jacobi pivots and a bound on the tail control the spectral estimate.",
          "The compression of the infinite operator, response kernel and wavefront asymptotics use the analytic argument in the paper."),
]
