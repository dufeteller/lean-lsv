> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Active objective: fully formalized weak LSV existence

The objective is the book's weak existence theorem, not only an entropy
identity or an existence theorem conditional on a pre-existing joint solution.
The reference is `output/lsv-book-zenodo/additions/unified-existence.tex`,
Theorem `th:unified-existence`, with proof in `unified-existence-proof.tex`.
The real-factor/positive-factor/singular examples and their unchanged exponent
budgets remain applications to be connected, not silently replaced by a
bounded-coefficient model.

## Completion requirements

1. Explicit Lean coefficient/initial-data assumptions faithfully representing
   the theorem's M1--M4 budgets and scalar constructions; M5 for the optional
   global physical-coordinate assertion. No joint solution hidden in data.
2. Construct the scalar target and its positive density/score estimates, with
   the stated time/spatial measurability and initial-law generality.
3. Construct the positive finite periodic systems (and their solutions),
   preserving mass and the prescribed scalar marginal; justify every limit
   internal to a fixed coefficient/domain.
4. Derive the uniform moments, entropy entry and gradient estimates from
   those data without circular dependence on a limiting joint solution.
5. Prove compactness, choose a single compatible subsequence, identify the
   actual conditional moments and calibrated/mixed fluxes and preserve the
   time-zero law. Existing abstract convergence tools must be instantiated.
6. Prove positive-time spatial and space-time Sobolev assertions at the
   original strict exponent ranges. Include weak conditional identities,
   weak root/quotient formulas and energy identification in the same object.
7. Produce a narrowly continuous probability curve satisfying the full
   nonlinear Fokker--Planck equation and the prescribed marginal at all times.
8. Prove/instantiate superposition and construct the probability space,
   continuous adapted processes and Brownian motions with the actual
   covariation and SDE integral identities. A named theorem supplied as an
   analytic axiom is not a completed proof.
9. Identify the Borel conditional expectation, show it positive finite off
   the irrelevant occupation-null set, and establish the true exponential
   martingale. Handle physical coordinate change and nonattainment as stated.
10. Final kernel audit and a concrete nonvacuity instance (including the
    original real and positive model profiles). No sorry, admit, custom
    analytic axiom, or substitution of a weaker conclusion.

## Current live work

Finite-step and finite-grid existence are now PROVED, using a fully checked
MIT-licensed Brouwer development vendored at a pinned commit. It compiles with
our unchanged toolchain/Mathlib; its kernel closure has only standard axioms.
Concrete real Fourier generators, their regularity/mean-zero profiles and a
basis of their true span discharge all finite-basis independence premises.
Every solved step satisfies the actual finite weak equation and entropy bound.
A dependent induction constructs every finite time grid from independent scalar
grid data, with positive smooth joint densities and exact probability marginals.

This is NOT the periodic PDE existence theorem or full weak existence: scalar
target construction and score estimates, Fourier exhaustion,
internal compactness/limits, uniform estimates on expanding tori and stochastic
reconstruction remain. No conclusion or coefficient assumption in items 1--10
has been removed. The latest audited checkpoint is verification/report.json.

The exact scalar time-averaging connection is now PROVED for the auxiliary
smooth fixed-torus stage. A scalar PDE curve (with initial joint density only)
constructs each grid; discrete scalar equations and grid masses are derived.
Compactness yields uniform ellipticity of its averaged price coefficients,
and their uniform consistency is proved as N tends to infinity. These are
not assumptions replacing the original scalar construction in item 2.

Uniform fixed-torus grid estimates are now PROVED for the constructed
systems: C2 bounds for actual averaged price coefficients, scalar-score
source bounds, primitive smooth factor envelopes, and a source constant
independent of N/m/kappa. The same constructed D,c satisfy their residual
identities, exact probability marginals, entropy supremum bound and the
summed H4-penalty/dissipation bound. These auxiliary smooth inputs still
need instantiation from the original coefficient assumptions. Next: derive
gradient/translation compactness and take the internal nonlinear PDE limit.
See GRID_ENERGY_STATUS.md. No requirement above has been removed.

The spatial compactness ESTIMATES for the same constructed finite
trajectories are now PROVED: ordinary Fisher bounds from actual centered
dissipation, exact probability masses, L2-in-time/L1-in-space gradient
bounds, and uniform spatial translation control. FTC, Fubini and periodic
translation invariance are derived, not assumed. See GRID_SPATIAL_STATUS.md.
Space-time compactness is NOT yet proved: next are time translations,
Fourier projection estimates and common subsequence extraction, then the
nonlinear periodic PDE limit. Original scalar/coefficient construction,
outer moment budgets/limits and stochastic reconstruction remain required.

Weak temporal moment control is now PROVED for the same constructed
trajectories: actual span weak equations/increments, generator bounds from
calibration, integrated H4-pairing Cauchy-Schwarz, penalty vanishing for
varying grids/spaces, finite-step interpolant identification on every cell,
and uniform L1-in-time translations for all available finite tests at once.
This is not strong density compactness and not a claim of time-translation
control in the full L1 density norm. Next: Fourier approximation/test density,
scalar modes, common subsequence extraction and the internal nonlinear limit.
See GRID_MOMENT_TIME_STATUS.md. Original/external/stochastic requirements remain.

The current Fourier-test step now includes eventual membership of every
non-scalar mode, exact scalar-mode control through q, and actual L1 temporal
translation estimates for every fixed real trigonometric polynomial. Fourier
density and strong space-time compactness are still not proved. See
FOURIER_TEST_TIME_STATUS.md.

Fourier test density is now PROVED for original continuous rectangular
periodic lifts, by actual quotient descent and Mathlib Stone-Weierstrass.
Uniform weak-test moment temporal continuity is proved. These close only the
previous test-density gap; strong space-time density compactness and the
common nonlinear limiting construction remain open. See
CONTINUOUS_TEST_TIME_STATUS.md.

The actual cellwise space-time density is now constructed from the SAME
finite trajectories. Joint measurability, full space-time L1 mass T, spatial
L1 translations, and zero-extension boundary errors for continuous-test
moments are proved. Uniform family construction discharges the shared H4
budget. This is not yet strong space-time density compactness; that remains
the next missing analytic step. See ACTUAL_DENSITY_SPACE_TIME_STATUS.md.

For any FIXED continuous periodic spatial kernel, actual convolution of the
constructed densities now has uniform strong space-time L1 temporal
continuity. Kernel Fourier approximation, its uniform space-time error, and
its finite-rank identity are proved. Wrapped spatial translations are also
proved using actual AddCircle norms. Removing smoothing still requires a
constructed approximation of the identity and a uniform density error, then
strong compactness/common subsequence. This requirement has not been assumed
or dropped. See SPATIAL_FILTER_COMPACTNESS_STATUS.md.


The actual temporal equation is now PROVED for solved finite trajectories,
including both endpoints. Exact discrete integration by parts gives the initial
term; the actual diagonal H4 penalty vanishes for continuous temporal weights.
Left-endpoint quadrature consistency of the actual generator is derived for
Lipschitz temporal tests. The temporal weak residual tends to zero for every
fixed non-scalar real Fourier mode, with membership in the actual spaces proved.
This is not yet the limiting PDE: identification of both time integrals with
the common density/generator limit, scalar modes, C2 test exhaustion, and the
continuous law curve/initial trace remain required. External and stochastic
requirements above are unchanged. See ACTUAL_TEMPORAL_RESIDUAL_STATUS.md.


The SAME constructed strong density/nonlinear flux limit now satisfies the
actual limiting weak identity for ALL real Fourier modes, including scalar and
constant modes. Time integrals are identified by Fubini, periodic integration
by parts and exact zero extensions; scalar increments are derived from exact
marginal closure with no invented Galerkin penalty. The original smooth initial
density occurs explicitly. This is not yet all smooth test functions or the
continuous probability curve: C2 periodic test exhaustion and all-time law/trace
construction remain, as do all original/external/stochastic requirements above.
See ACTUAL_WEAK_FOURIER_STATUS.md.


The true weak identity is now CLOSED under uniform approximation of actual
test values and the four spatial generator weights, with integrability derived
from the SAME constructed density and fluxes. This closure lemma does not assume
such an approximation in the coefficient data and does not prove its existence.
A rectangular scalar-parameter Leibniz rule and coordinate derivatives of
continuous-kernel periodic convolutions are now proved. Still needed: total
Frechet differentiability to match fderiv-based partialX/partialY, effective C2
Fourier approximation, then full test exhaustion/law curve and all original
external/stochastic obligations. See WEAK_TEST_CLOSURE_STATUS.md.


The full Frechet connection for continuous-kernel periodic test convolutions
is now PROVED, including the actual fderiv-based second/mixed generator
coordinates. Global periodic derivative bounds and a physical-torus translation
modulus are derived, not assumed. The actual positive tent kernel gives uniform
approximation of all SIX spatial C2 test coordinates with one derived constant.
Remaining: finite Fourier-kernel replacement with simultaneous jet error,
finite polynomial weak identities and closure to all smooth tests. All-time
law/trace and original/external/stochastic requirements remain unchanged.
See FRECHET_TEST_SMOOTHING_STATUS.md.


Effective C2 Fourier approximation and finite polynomial weak identities are
now PROVED and assembled. `actual_weak_identity_smooth_periodic` gives the true
weak identity for every smooth periodic spatial test, with the SAME density and
conditional flux limit and the initial density. No approximation/exhaustion
premise remains. `exists_periodic_occupation_weak_density` constructs this
occupation density directly from the independent auxiliary smooth scalar data
and coefficient profile, by invoking the actual finite construction/extraction.
It is NOT yet a narrowly continuous joint law curve, all-time marginal or narrow
initial trace, nor the original Borel/whole-space/stochastic theorem. Test scope
is separated beta(t)*phi(x,y), beta Lipschitz C1 with beta(T)=0. All requirements
above remain intact. See PERIODIC_OCCUPATION_WEAK_STATUS.md.


Pointwise asymptotic equicontinuity of the SAME selected moments is now
PROVED, first from actual grid switch counting and finite increments, then
for all Fourier modes, finite polynomials and EVERY continuous periodic test.
The defect is derived from tau and the actual vanishing H4 penalty; scalar
modes use exact marginal closure with no invented penalty. Initial moments
are exact and their nearby-time control is uniform in the tail of the sequence.
A common endpoint index, independent of test values, constructs one smooth
positive mass-one density at each real time with all these moments. The
limiting continuous probability curve and its narrow initial trace are NOT
constructed yet. All original/external/stochastic obligations remain intact.
See POINTWISE_MOMENT_TIME_STATUS.md.

## Constructed continuous moments checkpoint (2026-10-26)

Actual continuous periodic test moments now converge uniformly on [0,T], on
the SAME selected density subsequence. Their constructed continuous limit is
ae the moment of that same density and has the exact initial moment. All-time
linearity, positivity, mass-one normalization and test supremum bounds are
proved. Representation by a common probability curve, narrow initial trace
and all-time marginal identification remain; original outer and stochastic
requirements are unchanged. See CONTINUOUS_DENSITY_MOMENTS_STATUS.md.

## Constructed torus probability curve checkpoint (2026-10-26)

A genuine narrowly continuous probability curve is now constructed from the
SAME moment functional using kernel-checked Riesz representation. Its initial
law is explicitly the original initial Lebesgue density pushed to the torus;
its price marginal equals the prescribed q(t,x)dx law at EVERY time, as
probability measures. The bundled auxiliary existence theorem includes the
same occupation moments/density and actual nonlinear weak equation. Still
required: typed occupation-measure equality and quotient generator connection,
original Borel scalar construction, original outer limits/regularity ranges
and stochastic reconstruction. See TORUS_PROBABILITY_CURVE_STATUS.md.

## Typed occupation measure checkpoint (2026-10-26)

Borel evaluation measurability is derived from narrow continuity by Portmanteau
and Borel-set induction. The actual law curve defines a Markov kernel and a
finite time-torus compProd occupation measure. Tensor-test uniqueness proves
equality with the pushforward of the SAME weighted Lebesgue density. Arbitrary
Borel real tests, unbounded included, have exact integral and integrability
transfer formulas. Still required: quotient coefficients/generator connection,
original Borel scalar/outer-limit classes and stochastic reconstruction.
See TORUS_OCCUPATION_MEASURE_STATUS.md.

## Actual quotient price variance checkpoint (2026-10-26)

Borel representatives restore original rectangle coordinates ae; every Borel
rectangular field has exact law integral/integrability transfer. Measurability
of the SAME conditional moment is derived, its positive completion equals
it ae, and the actual completed effective variance times p equals the
identified price flux. The resulting Borel positive torus variance has law
occupation integrability DERIVED from the actual flux, with no uniform lower
bound or denominator regularisation. Remaining: full covariance/drift and
quotient generator connection, original scalar/outer limits and stochastic
reconstruction. See ACTUAL_TORUS_VARIANCE_STATUS.md.

## Full actual torus generator checkpoint (2026-10-26)

All physical-coordinate covariance components and factor drift are now Borel
and law-integrable by identification with the SAME actual fluxes. The original
correlation bound proves nonnegative covariance quadratic form. The full
generator weak equation is transported to the law occupation and then to
iterated time-law integrals, with temporal/generator integrability derived
before Fubini. Auxiliary existence is bundled with no joint-law/limit input.
Still required: original Borel scalar target/scores, outer smoothing/limits
and original model exponent budgets, superposition/processes/Brownian and
true martingale. See FULL_TORUS_GENERATOR_STATUS.md.

## Autonomous factor marginal and scalar-envelope checkpoint (2026-10-26)

The SAME constructed joint law now projects to a narrowly continuous factor
law satisfying the autonomous one-dimensional weak equation; no independent
scalar law or uniqueness is assumed. All nonnegative scalar moment integrals
transfer exactly, including infinity. Finite Borel physical-envelope budgets
derive genuine joint weighted L1 and preserve the same bound B. This does NOT
yet turn scalar FP laws into the global weak SDE laws quantified in original
M2-M4. That bridge, conditional M3/entropy entry, original Borel scalar target,
outer limits and stochastic reconstruction remain.
See AUTONOMOUS_FACTOR_LAW_STATUS.md.

## Conditional real-power moments checkpoint (2026-10-26)

Probability inverse Jensen is derived by a square/tangent estimate and power
Jensen; no uniform lower bound or second moment is introduced. Conditional
probability laws are built from p/q with proved integral rules. Actual same
density M^beta and M^-beta integrated bounds have constant one for every real
beta>=1. Both calibrated ratios are integrable and bounded by same-order
primitive moment products under that constructed conditional law. Still
required: integrated Holder A_beta/B_beta and K estimates for uniform M3,
integrable-source M4 entropy entry, original scalar/SDE/outer/stochastic
requirements. See CONDITIONAL_POWER_BUDGETS_STATUS.md.

## Exact primitive Hölder checkpoint (2026-10-26)

General weighted Hölder and integrated conditional Jensen now give the exact
beta*A/beta*B primitive product bound, instantiated to the SAME constructed
strong density limit with all fixed-torus prerequisites derived. This does
not yet prove the per-time uniform M3 bound, the integrated ratio/K budgets
or the scalar-SDE bridge. Original outer/stochastic obligations remain.
See PRIMITIVE_HOLDER_STATUS.md.

## Integrated calibrated ratio checkpoint (2026-10-26)

Both calibrated ratio powers are now genuinely jointly integrable and bounded
by the exact primitive beta*A/beta*B product, for the SAME constructed strong
density limit. Fibre integrability precedes Fubini; lower moments are derived.
K, per-time uniform budgets and all original outer/stochastic requirements
remain. See INTEGRATED_RATIO_BUDGETS_STATUS.md.

## Integrated K and shifted-K checkpoint (2026-10-26)

K>=0 and its inverse calibrated-flux representation are derived. Both
q*K^beta and q*(1+K)^beta are integrable and obey the exact primitive
beta*A/beta*B bound for the SAME constructed density. No K moment is an input.
Uniform per-time M3, original scalar/SDE budgets, integrable-source entropy
entry, outer limits and stochastic reconstruction remain.
See CONDITIONAL_DEFECT_BUDGETS_STATUS.md.

## Timewise conditional budgets checkpoint (2026-10-26)

At almost every time, all four conditional moments are integrable and bounded
by the exact SPATIAL primitive R(t), for the SAME constructed density. Uniform
primitive R(t)<=C transfers the same C without changing exponents. This does
not yet derive R(t)<=C from original scalar-factor M3 envelopes or close the
scalar-SDE bridge. Original entropy-entry/outer/stochastic obligations remain.
See TIMEWISE_CONDITIONAL_BUDGETS_STATUS.md.

## Scalar marginal envelopes checkpoint (2026-10-26)

Scalar envelope moments under r(y)=integral_x p(x,y) now derive joint
primitive integrability and all four conditional budgets, with exact beta*A
and beta*B exponents and constant one. No primitive joint moment is an input.
Identification with the global scalar SDE laws quantified in original M3
remains required. Original entropy-entry/outer/stochastic obligations remain.
See SCALAR_ENVELOPE_BUDGETS_STATUS.md.

## Actual timewise scalar envelopes checkpoint (2026-10-26)

The SAME constructed density now has all four conditional budgets derived
from scalar-envelope moments at almost every time. Uniform transfer requires
R(t)<=C only for delta<=t, so no uniform near-zero budget is introduced.
No primitive joint moment is an input. Original scalar-SDE-law identification,
entropy-entry, outer and stochastic requirements remain.
See ACTUAL_SCALAR_ENVELOPE_BUDGETS_STATUS.md.

## Timewise factor-law moment identification (2026-10-26)

Each nonnegative Borel physical-envelope moment of the SAME continuous factor
law now equals its actual density moment at almost every time, allowing
infinity. Finite law moments derive genuine scalar-density integrability.
The four uniform conditional budgets follow from those law moments after
delta. Original scalar-SDE realization, entropy-entry, outer and stochastic
requirements remain. See FACTOR_LAW_MOMENT_IDENTIFICATION_STATUS.md.

## Local integrated M4 sources checkpoint (2026-10-26)

A scalar-law source budget on [delta,T] now derives actual joint source
integrability and a nonnegative L1 temporal forcing with the same bound B.
No uniform-in-time or near-zero source budget is added. Actual k^2 plus a
nonnegative scalar remainder is instantiated, allowing the E2 source shape
without demanding a d^2 budget. E2 weak entropy inequality and integrable-
forcing entropy entry remain, as do original scalar/outer/stochastic needs.
See LOCAL_M4_SOURCE_BUDGETS_STATUS.md.

## AC entropy comparison with L1 forcing (2026-10-26)

The auxiliary AC comparison H'+c exp(2H)<=f is proved with genuinely L1
forcing and no starting-entropy bound. Its primitive and exponential chain
are derived, and energy coercivity c/Q plus integrated dissipation are linked.
Actual weak entropies are NOT assumed AC. The BV/downward-jump extension
remains essential before invoking this for the weak construction. Original
scalar/outer/stochastic requirements remain. See ENTROPY_ENTRY_AC_STATUS.md.

## BV entropy comparison including threshold (2026-10-26)

The comparison now holds for BV entropy under the integrated energy
inequality, with only local L1 forcing, no starting entropy bound, and the
book threshold/coercivity c/Q. BV exponential integrability is derived.
The monotone transform integral inequality retains jump and singular losses.
The derivative inequality is derived from the full antitone correction,
which is proved equivalent to integrated energy increments. Essential
remaining bridge: construct this representative/integrated inequality from
the Fourier limit's distributional smooth-test entropy inequality. It has
NOT yet been applied to that LSV weak entropy. Original scalar, uniform
outer and stochastic requirements remain. See ENTROPY_ENTRY_BV_STATUS.md.


## Checkpoint 2026-10-26: distributional inequality to BV representatives

See DISTRIBUTION_BV_STATUS.md. The smooth-test inequality and local L1 data
now yield right-continuous BV representatives and integrated dissipation
increments at every pair of times in any strict interior compact interval,
for each approximation index. The representative and increments are no longer
assumed in this scalar bridge. Right-continuous uniqueness before the right
endpoint proves compatibility on interior overlaps. Global packaging, endpoint
traces and instantiation from the actual LSV construction remain to be closed.
The original unified stochastic existence theorem is NOT complete.


## Checkpoint 2026-10-26: global BV, endpoint traces and actual finite entropy

See GLOBAL_BV_TRACES_STATUS.md. A single right-continuous local-BV entropy is
now constructed on the entire open time domain. Positive-time L1 endpoint
budgets and an a.e. lower bound yield a unique finite final trace, BV on each
[delta,T], and integrated increments up to T. Corrected initial traces may
be extended-real; no finite initial entropy or initial source integral is
assumed. Actual solved Fourier trajectories now supply a tested entropy
inequality with a derived uniformly bounded O(tau) quadrature residual.
The residual tends to zero along the selected meshes. Instantiating nonlinear
entropy/source convergence and limiting dissipation for the actual density
subsequence remains an explicit open analytic connection. The full original
stochastic existence theorem is NOT complete.


## Checkpoint 2026-10-26: entropy of the ACTUAL limit identified

See ACTUAL_ENTROPY_IDENTIFICATION_STATUS.md. The actual uniform density L2
budget is now derived from Fisher by a proved rectangular W1,1 estimate.
Vitali identifies joint and conditional entropy for the same constructed
strong limit, without imposing a.e. density convergence. Actual time-cell
entropy is identified with the scalar entropy in the discrete inequality;
its L1(time) and smooth-test convergence are proved. The actual H source is
also identified in L1 by sampled primitive products and spatial integration.
J, Hx and the actual variational-dissipation instantiations remain open.
No uniform expanding-torus L2 bound is asserted. The unchanged unified
stochastic existence theorem is NOT complete.

## Checkpoint 2026-10-26: actual J/Hx conditional fields

See ACTUAL_SOURCE_MOMENTS_STATUS.md. Conditional moments of every continuous
primitive weight converge strongly L1 for the same already selected density
limit. This identifies V, inverse V and V*ellX moments, the actual finite K
field of J, and the actual n centering of Hx, with exact cell and limiting
conditional-law/flux identities. Fixed-torus bounds are derived internally.
The full J scalar multiplier, quadratic Hx field and actual space-time dual
weak-dissipation instantiations are STILL OPEN; the entropy wrapper retains
hG/hQ/hdual. Neither the actual entropy-to-BV connection nor the original
unified stochastic existence theorem is complete.

## Checkpoint 2026-10-26: full actual J and Hx source convergence

See ACTUAL_J_HX_IDENTIFICATION_STATUS.md. The scalar multiplier of J now
handles the derivative of the ACTUAL time-averaged price coefficient via
(a_i q_i)'=average_i((a q)_x). The complete quadratic Hx source uses the
actual calibrated flux and n of the same constructed density. Both sources
are identified exactly in the finite inequality and converge strongly L1
in time. Actual full-source convergence under compact time tests is proved.
`selected_variational_limit_with_identified_sources` removes hG as well as
hE. Its dual-dissipation hQ/hdual remain open; the original full stochastic
existence theorem and the actual entropy-to-BV instantiation remain incomplete.

## Checkpoint 2026-10-26: actual space-time derivatives and factor dissipation

See ACTUAL_DENSITY_FACTOR_DISSIPATION_STATUS.md. Both spatial weak derivatives
of the same actual density are constructed from solved finite Fisher bounds,
using ALL smooth periodic space-time tests. The factor dissipation is now
exactly identified with eta^2 |D_y p|^2/p and its dual supremum, with no weak
derivative or dual-energy hypothesis added. The actual finite centered price
flux derivative, quotient-energy identity and IBP dual bound are proved.
Actual PRICE dual-field convergence, its weak conditional connection, and
the combined temporally tested dissipation remain open. Full hQ/hdual are
NOT discharged; full weak existence and entropy/BV instantiation remain false.


## Checkpoint 2026-10-26: actual centered price and total dissipation

See ACTUAL_CENTERED_PRICE_TOTAL_DISSIPATION_STATUS.md. The actual centered
price coefficients converge strongly L1 for the SAME density limit. Actual
finite-cell IBPs give a joint dual inequality with one common energy budget.
The price-flux weak derivative is constructed and its quotient energy equals
the actual dual supremum. The two components assemble exactly, with a proved
liminf bound and no assumed scalar energy convergence. Main entry point:
`actual_total_dissipation_passage`. This closes the UNWEIGHTED fixed-torus
passage only. The full compact-time-tested hQ/hdual, the actual conditional
p-score bridge, expanding-torus passage and stochastic theorem remain open.


## Checkpoint 2026-10-26: actual entropy with ALL temporal tests

See ACTUAL_ALL_TEMPORAL_ENTROPY_DISSIPATION_STATUS.md. The fixed smooth torus
entropy passage now uses one pair of actual weak price-flux/factor-density
derivatives chosen BEFORE all compact nonnegative temporal tests. Actual
five-coefficient convergence supplies hQ; the finite a.e.-in-time joint dual
inequality supplies hdual. Localization of the unweighted exact supremum
identifies the weighted energy of these SAME fields, including vanishing
weights, without a smooth square root, weighted density of tests or fresh
weighted representatives. `actual_entropy_dissipation_all_time_tests` has
only the existing S, hg and L inputs; all weighted integrabilities are proved.
The original Borel/expanding-torus/stochastic theorem and actual global-BV
instantiation are NOT claimed complete. Full original-theorem flags stay false.


## Checkpoint 2026-10-27: actual BV entropy and final trace

See ACTUAL_ENTROPY_BV_TRACES_STATUS.md. `actual_entropy_BV_and_trace` derives
one actual global interior BV/right-continuous entropy representative from
the same constructed density and actual entropy inequality. Compact-interval
integrabilities, the finite-cell probability lower bound, its limit and
its pointwise transfer are all derived. The same representative satisfies
all interior-pair energy inequalities and has a finite terminal trace with
the terminal energy inequality. No finite initial entropy is added.
This closes the fixed smooth torus BV/traces instantiation; original
uniform entropy-entry estimates, expanding tori and stochastic realization
remain open. Original full-theorem verification flags stay false.


# Finite entropy coercivity — 27 October 2026

Three modules compile and are kernel-audited:
- `TorusEntropyCoercivity.lean`: actual fibre FTC bound, weighted Cauchy–Schwarz,
  exp(E) <= 1/Ly + sqrt(Q Ay), and exp(2E) <= 4 Q D above log 2 when Ly >= 1.
- `SelectedEntropyCoercivity.lean`: inverse-factor budget and threshold coercivity
  for the actual selected finite solved densities, on every active time cell.
- `TorusGaussianEntropyLower.lean`: subprobability-reference entropy inequality
  and E >= - integral p(y-c)^2 - log(sqrt(pi)), independent of period except
  through the explicit moment. No moment bound is assumed to have been proved.

The finite inverse-factor budget is derived from the existing smooth coefficient
profile on a FIXED torus. Its outer uniformity is not claimed. All new roots use
only propext, Classical.choice and Quot.sound; there are no proof holes.
Full build: 4140 jobs. Audited roots: 1534 project + 4 vendored = 1538.

## Next essential block
Derive conditional fibre coercivity for the actual weak density from its weak
factor derivative and moment budget. One cannot infer this from energy lower
semicontinuity alone: D_limit <= liminf D_n is the wrong direction for that
argument. Only then apply the existing BV threshold comparison to the actual
weak solution. Original scalar uniform moment realization and outer compactness,
positive/singular factors and stochastic reconstruction still remain. The full
original theorem remains unproved. No book source has been changed.


# Actual exponential entropy damping and BV entry — 27 October 2026

## Verified result

`actual_entropy_BV_energy_and_entry` constructs, from the existing selected solved
family S and its actual StrongDensityLimit L, a single right-continuous entropy
representative H, the actual weak derivative dissipation representative r, Q>0,
and a finite terminal trace. It retains the original all-pairs weak-gradient
energy inequality and gives, for every 0<a<b<T,

    H(b) <= integral_a^b (|G| + c/Q)
            - (1/2) log(2 (c/(4Q)) (b-a)),   c=(1-rhoStar)/8.

It also gives the corresponding explicit bound on c integral_b^T r.timeEnergy.
Neither H(a) nor the initial entropy value is present in the entry bound.

## Proof route (and exact limitation)

1. Actual finite threshold coercivity implies exp(2 E_n)<=4+4 Q D_n.
2. The finite entropy inequalities and convergent entropy/source tests give
   convergent upper bounds for integral phi exp(2 E_n).
3. Fatou with moving bounds proves the distributional inequality

       E' + (c/(4Q)) exp(2E) <= G + c/Q.

   This does not assume uniform integrability or convergence of D_n. The
   exponential entropy integrability is proved separately by Fatou from the
   existing actual finite budgets.
4. The global BV construction and energy comparison apply. Uniqueness of
   right-continuous representatives identifies this H with the already
   constructed entropy representative carrying the genuine weak energy.
5. Its lower bound and terminal trace give the terminal dissipation estimate.

**NOT proved:** exp(2E)<=4Q*r.timeEnergy almost everywhere. Lower semicontinuity
of D_n is insufficient for that assertion. The missing direct argument is a
weak periodic fibre W1,1 estimate (including the common-null-set slicing and
conditional entropy integration), then weighted Cauchy–Schwarz for the actual
Dy. No such estimate was silently added as a premise. The present theorem
closes BV entry by an alternative route, not this direct coercivity lemma.

## Scope

The existing smooth auxiliary torus, with factor period >=1 as in the expanding
approximation, is used. No new original coefficient assumption is imposed.
Q is derived on that fixed torus; its outer uniformity under the original
scalar moment bounds is still unproved. Full original Borel/whole-space,
positive/singular and stochastic reconstruction obligations remain open.
No book source was edited.

## Verification

Full build: 4145 jobs, success. 1545 project theorem roots + 4 vendored roots
were audited, all with only propext, Classical.choice, Quot.sound.
No sorry/admit/new axiom/unsafe/native_decide in project source.
Logs: verification/{build,axioms,statement}-actual-exponential-BV-entry.txt.
