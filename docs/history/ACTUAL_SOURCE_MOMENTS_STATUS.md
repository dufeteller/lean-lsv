> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Actual J/Hx conditional fields — checkpoint 2026-10-26

## Scope: a genuine advance, not a completed entropy theorem

The actual selected finite solutions and the SAME `StrongDensityLimit` now
supply the raw conditional moments, the K field of J, and the n field of Hx.
The whole original selected index is retained in every L1 conclusion. Neither
source convergence nor an additional density a.e. convergence field is assumed.

**This checkpoint does not finish J, Hx or the weak-dissipation connection.**
In particular `selected_variational_limit_with_identified_entropy` STILL has
explicit `hG`, `hQ`, `hdual` premises. They have not been discharged by these
new conditional-field results. The original stochastic existence theorem and
the actual weak entropy-to-global-BV instantiation remain incomplete.

## Proved and compiled

- `actual_conditional_source_moment_L1` proves L1 convergence of normalized
  sampled moments for every continuous primitive weight F. The numerator
  convergence follows from actual sampled products and factor integration.
  The denominator estimates and limit follow from the smooth scalar curve,
  its time grid and compactness. Reciprocal multiplication uses only these
  derived estimates.
- `actual_source_moments_L1` specializes this to V, V inverse and V*ellX.
- `sourceK_conditional_moments` proves that the K in the finite entropy
  inequality equals M*E[V inverse | X]-1.
- `covariance_mean_raw_moments` proves n=E[V*ellX | X]/M for those SAME cells.
- The on-cell theorems identify these moments exactly with the data of the
  solved Fourier trajectories, rather than with an unrelated approximation.
- `sourceMoment_uniform_bound` derives all fixed-torus moment bounds from
  compact primitive bounds and probability normalization.
- `sourceMoment_variance_positive_lower` derives a strictly positive lower
  bound on M ON THE FIXED SMOOTH TORUS from the compact inverse-V bound.
  No such bound is asserted uniformly on expanding tori or for original V.
- `bounded_moment_product_L1` and `positive_moment_quotient_L1` perform the
  nonlinear passage from strong L1 convergence, with all a.e. sub-extractions
  internal; their conclusions concern the whole given sequence.
- `actual_entropyK_field_L1` identifies the ACTUAL finite K field strongly L1.
- `actual_covariance_mean_L1` identifies the ACTUAL finite n field strongly L1.
- `limitEntropyKField_actual_conditional_law` identifies the limit K with the
  conditional moments of the SAME constructed limit density.
- `limitCovarianceMeanField_actual_flux` identifies n with the ellX-weighted
  conditional mean under the ACTUAL calibrated flux of that density.

## Concrete remaining work, not hidden assumptions

1. J: prove and instantiate convergence of the actual scalar multiplier
   q_i*(a_i'+a_i+a_i*S_i)^2/a_i, including the spatial derivative of the
   time-averaged a_i; combine it with the now identified K field and integrate
   in x/time. K convergence alone is not J convergence.
2. Hx: combine the now identified n with the calibrated flux and sampled
   ellX and averaged a in the quadratic source, with actual finite-field
   identity, coefficient bounds, integrability and spatial/time integration.
   n convergence alone is not Hx convergence.
3. Dissipation: define the actual space-time dual tests for the two fields,
   prove finite-cell integration-by-parts identities and their energy bounds,
   pass the actual coefficients and shifts to the limit, and use the weighted
   representation theorem to identify weak derivatives of this same p/flux.
   Existing generic two-dimensional weak derivative theorems that assume a
   finite dual bound are not, by themselves, this construction instantiation.
4. Discharge hG/hQ/hdual in the entropy connection and only then invoke the
   global BV/traces bridge for the actual weak solution. The book's outer
   approximations and stochastic reconstruction remain separate obligations.

## Hypothesis discipline

All actual results here concern the existing smooth fixed-torus approximation
with `SmoothFactorTimeProfile` and an already constructed `StrongDensityLimit`.
No original coefficient assumption is strengthened; none of these theorems
claims the corresponding outer construction has been completed. Finite-torus
bounds may depend on the primitive approximation and rectangle. In particular
no original lower bound on V, M or eta is inferred or imposed.

The book sources have not been edited. No sorry/admit, new analytic axiom,
unsafe proof or native_decide is used. Verification is recorded in:

- verification/build-actual-source-moments.txt
- verification/axioms-actual-source-moments.txt
- verification/statement-actual-source-moments.txt

## Successor checkpoint

ACTUAL_J_HX_IDENTIFICATION_STATUS.md now closes full J and quadratic Hx
assembly, their exact scalar finite-source identities, scalar time L1 limits
and the combined source-test convergence. The entropy wrapper no longer
assumes hG. Only the dissipation instantiation hQ/hdual remains open in that
wrapper; original outer and stochastic obligations are still separate.
