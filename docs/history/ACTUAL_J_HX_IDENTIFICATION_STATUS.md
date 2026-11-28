> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Actual J and Hx source identification — checkpoint 2026-10-26

## Completed at the existing auxiliary smooth fixed-torus stage

For the SAME `SelectedFiniteDensitySequence S` and any of its already
constructed `StrongDensityLimit L`, the complete actual J and Hx sources now
converge strongly in space-time L1 and in scalar time L1. The scalar source
sequences are proved exactly equal to those in the solved finite entropy
inequality. Neither source convergence nor an additional a.e. density
convergence premise is supplied to these actual-source theorems.

The full source convergence hypothesis is discharged in
`selected_variational_limit_with_identified_sources`. Its only remaining
analytic convergence/energy premises are the actual dual-dissipation
`hQ` and `hdual`. This checkpoint does NOT identify the dissipation with
space-time weak derivatives, and does NOT complete the original unified
whole-space stochastic existence theorem.

## Scalar multiplier of J

`ScalarSourceSampling.lean` proves consistency of actual time averages of a
smooth periodic scalar field and its spatial derivatives from compact bounds.
All time smoothness belongs to the already time-mollified auxiliary stage;
none is imposed on the original Borel coefficients.

`price_source_field_flux_average` differentiates the actual identity

    a_i q_i = average_i(a q)

and proves exactly

    q_i (a_i' + a_i + a_i S_i)^2 / a_i
      = (average_i((a q)_x) + average_i(a q))^2 / average_i(a q).

Thus the spatial derivative of the quotient a_i is genuinely handled. It is
not silently replaced by a sampled derivative of a. The numerator and the
positive denominator converge by the proved average consistency. Bounds are
derived from the existing scalar curve and fixed-torus source budgets.
`limitScalarJMultiplier_book_formula` identifies the limiting expression with
q(a_x+a+aS)^2/a.

`actual_entropyJ_density_L1` combines this multiplier with the ACTUAL finite
K field previously identified from this density. `entropyJDensity_on_cell`
and `entropyJDensity_spatial_integral` identify the exact scalar J_i of the
finite entropy inequality. `actual_entropyJ_source_time_L1` concludes scalar
L1(time) convergence on (0,T).

## Quadratic assembly of Hx

The complete source density is written

    a_i F_i (ellX_i - n_i)^2,     F_i = (V_i/M_i) p_i.

`centered_flux_source_L1` proves its continuity from strong L1 of F_i and n_i
and the actual bounded primitive multipliers. All a.e. extractions needed for
the nonlinear product are internal; its conclusion holds along the whole
given selected index. No pointwise convergence of p_i is added.

`covarianceMeanField_uniform_bound` derives the n bound from the already
proved raw moment bounds and fixed smooth torus lower bound on M. Those
bounds are not asserted uniformly on expanding tori or original coefficients.

`actual_entropyHx_density_L1` applies this to the actual calibrated flux of
the SAME density limit, actual averaged a and sampled ellX. The previous
`limitCovarianceMeanField_actual_flux` identifies the limiting n as its
ellX-weighted conditional mean under this same calibrated flux.

`finiteEntropyHxDensity_actual_field` proves the exact finite-cell equality
with a_i w_i p_i (ellX_i-n_i)^2. Spatial integration identifies the actual
scalar sourceHx_i. `actual_entropyHx_source_time_L1` proves convergence in
L1(time) of that very scalar sequence.

## Full source connection

`entropySource_components` proves the identity for the ACTUAL finite source
G_i=(2H_i+J_i/2+Hx_i/2)/(1-rhoStar). `actual_entropy_source_test_limit` proves
convergence under every genuine smooth compact time test. Test support
justifies equality of global-volume and active-time integrals; all component
integrability obligations are proved.

`selected_variational_limit_with_identified_sources` eliminates BOTH the
entropy convergence and source convergence premises. Its right side is the
integral of the actual limit source, not an unspecified number G.

## Hypotheses and remaining scope

- No hypothesis is added to the book's original coefficients.
- All actual conclusions here concern the existing smooth periodic
  auxiliary construction and its same strong density limit.
- Positive lower bounds on q/V/M and compact coefficient bounds are DERIVED
  at that fixed smooth stage. No uniform whole-space lower bounds are claimed.
- The original Borel scalar construction, expanding-torus/outer coefficient
  passage, positive/singular class applications and stochastic reconstruction
  remain separate obligations in EXISTENCE_TARGET.md.
- The actual dissipation's dual tests must still be constructed and identified
  with the same density's weak derivatives before the actual entropy/BV bridge
  can be declared fully closed.

The book has not been edited. The kernel audit uses only the standard
propext, Classical.choice and Quot.sound axioms, with no sorry/admit,
new analytic axiom, unsafe proof or native_decide.

Verification:
- verification/build-actual-J-Hx.txt
- verification/axioms-actual-J-Hx.txt
- verification/statement-actual-J-Hx.txt

## Successor checkpoint

ACTUAL_DENSITY_FACTOR_DISSIPATION_STATUS.md constructs the actual p's two
space-time weak spatial derivatives and identifies its factor dissipation.
The actual finite centered price IBP/energy bound is also proved. The price
limit and combined full dual-dissipation connection are still open; hQ/hdual
are not yet discharged in selected_variational_limit_with_identified_sources.
