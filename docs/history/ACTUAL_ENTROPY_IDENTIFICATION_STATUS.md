> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Actual density entropy identification — checkpoint 2026-10-26

## Scope and honesty

This checkpoint discharges the entropy-convergence premise for the SAME
`SelectedFiniteDensitySequence` and ANY of its already constructed
`StrongDensityLimit` objects. It also identifies the H source. It DOES NOT
complete the J/Hx source or variational-dissipation instantiations, hence does
not close the full LSV entropy-to-BV connection or the original unified
stochastic existence theorem. Book sources are unchanged.

## Entropy is now identified, not postulated

1. `scalar_interval_W11_bound` derives the one-dimensional bound from FTC,
   absolute integral monotonicity and integration over the reference point.
2. `density_square_anisotropic` applies that bound in both spatial directions
   and integrates the product of the slice envelopes. No Sobolev estimate or
   density moment is assumed independently.
3. `density_square_fisher` and `density_square_uniform_budget` give the
   actual uniform L2 space-time budget from the stored Fisher budget and
   the actual probability constraints of the solved trajectories.
4. `entropy_vitali_from_strong_density` derives entire-sequence entropy L1
   convergence from strong density L1 and this square budget. A.e. density
   convergence is not an extra premise: subsequent extractions are internal
   to the proof, and the conclusion is for the full given subsequence.
5. `actual_joint_entropy_L1` instantiates this for the SAME constructed
   density limit on the actual active cylinder.
6. `sampledMarginal_positive_active_bounds` and
   `sampledMarginal_active_ae_tendsto` derive the positive scalar bounds and
   convergence of the actual time-cell samples from the primitive smooth
   scalar curve, its periodicity, the time-cell modulus and the actual mesh.
7. `actual_conditional_entropy_L1` identifies the conditional entropy
   integrand using those actual sampled marginals. The limit is exactly
   p log(p/q), including p=0.
8. `gridConditionalEntropyDensity_formula` proves that this integrand is the
   entropy field of the actual finite cells. Spatial integration gives the
   precise scalar entropy appearing in the solved discrete energy estimate.
9. `actual_conditional_entropy_time_L1` concludes

       integral_0^T |E_index(n)(t) - integral p(t,z)log(p(t,z)/q(t,x)) dz| dt -> 0.

10. `actual_entropy_time_test_limit` discharges the smooth-time-test entropy
    convergence, including conversion from the active time measure to the
    global integral used by the discrete inequality.
11. `selected_variational_limit_with_identified_entropy` now invokes the
    actual tested approximation inequality WITHOUT an entropy convergence
    hypothesis. The source and variational convergence premises remain
    explicit there; they are not silently declared proved.

## H source identified

`trajectory_entropyH_sampling_identity` proves the exact sampled-coefficient
identity for the true finite H-source density p_i(k_i^2+d_i^2).
`actual_entropyH_density_L1` applies the existing sampled-product convergence
for the same density limit to the actual continuous primitive weight
k(t,x,y)^2+d(t,y)^2. `actual_entropyH_source_time_L1` then identifies the
scalar time-dependent H source by spatial integration. No convergence of an
independently supplied H-source sequence is assumed.

## Hypothesis check

All new actual-density theorems use the existing auxiliary smooth fixed-torus
stage and its already constructed trajectories. In particular:

- NO L2 bound is imposed on the density; it is derived from Fisher.
- NO additional a.e. density convergence is imposed on StrongDensityLimit.
- NO entropy convergence, marginal convergence or H-source convergence is
  imposed on the original coefficients.
- The positive lower bound for q belongs to the EXISTING smooth compact
  scalar approximation and is proved from compactness; it is not a global
  uniform lower bound for the original whole-space q.
- The L2 constant depends on the fixed rectangle and primitive approximation
  data. It is NOT claimed uniform on expanding tori, and is not a replacement
  for the book's smaller local exponents in the outer limit or positive-factor
  cases.

## Remaining concrete work

1. Instantiate J using the actual sampled variance and inverse-variance
   conditional moments and the actual sampled/averaged scalar price score.
2. Instantiate Hx using the conditional mean of the actual logarithmic
   price derivative of variance and the calibrated flux of this same limit.
3. Define the finite dual dissipation fields for the actual trajectories,
   derive their tested energy bounds, pass their coefficients to the limit,
   and identify the supremum with the weak derivatives/conditional fields
   of this density using the existing generic weak-dissipation lemmas.
4. Combine these with the NOW PROVED entropy convergence and the global BV
   representative/traces theorem, then handle the outer coefficient/torus
   approximations under the unchanged book assumptions and exponent ranges.

These are not replaced by new coefficient assumptions, opaque data fields,
axioms, or assumed entropy inequalities for the desired weak solution.

## Verification

Full project: verification/build-actual-entropy-identification.txt.
Kernel dependencies: verification/axioms-actual-entropy-identification.txt.
Statements: verification/statement-actual-entropy-identification.txt.
No sorry/admit, new analytic axiom, unsafe proof or native_decide.

## Successor checkpoint

ACTUAL_SOURCE_MOMENTS_STATUS.md proves the actual conditional moment limits,
K convergence and n convergence/identification. The three remaining concrete
connections (full J multiplier, full quadratic Hx, actual weak dissipation)
are distinguished there; the full weak entropy theorem remains incomplete.
