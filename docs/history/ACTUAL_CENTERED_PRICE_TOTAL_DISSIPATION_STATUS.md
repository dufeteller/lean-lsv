> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

> The temporal connection listed as open in this historical checkpoint
> is now closed on the auxiliary fixed smooth torus. See
> ACTUAL_ALL_TEMPORAL_ENTROPY_DISSIPATION_STATUS.md (2026-10-26).
> Original outer/Borel/stochastic and actual global-BV tasks remain open.

# Actual centered price passage and total dissipation — 2026-10-26

## Scope and result

This checkpoint closes the **unweighted space-time dissipation passage on the
fixed auxiliary smooth torus**. It uses the existing solved finite Fourier
trajectories S, the existing smooth primitive time profile hg, and the SAME
already constructed strong density limit L. No weak derivative, dual bound,
coefficient limit, energy convergence, or additional model assumption is an
input to the actual identification/passage theorem.

Main entry point:

    LSV.SelectedFiniteDensitySequence.actual_total_dissipation_passage

It constructs Dx = weak partial_x F and Dy = weak partial_y p with

    F = V p / M,     M = (integral_y V p)/q,
    R = q_x/q + ell_x - n,
    n = (integral_y F ell_x)/q,

all determined by that SAME p. It proves integrability and the actual bound

    integral [a (Dx-R F)^2/F + eta^2 Dy^2/p]
      <= liminf_k sum_i tau_k D(p_{k,i}).

The two derivative identities hold against EVERY smooth periodic space-time
test, using the actual Frechet spatial derivative. There is no extra joint
positivity assumption on p: zero-density and zero-flux sets are treated in
the representation. The chosen Dy vanishes where p=0 and Dx where F=0.

## What is derived in this checkpoint

1. `sampledPriceScore_bounds_tendsto` derives the actual endpoint scalar
   score bound and limit. `associatedInversePrice_bounds_tendsto` treats the
   inverse of the true averaged price coefficient. Both bounds concern the
   fixed smooth auxiliary problem and are proved from its scalar curve;
   they are not new assumptions on the original unbounded model.
2. `actual_centered_price_shift_L1` proves strong L1 convergence of R_n
   along the entire already selected sequence. The conditional n_n limit
   comes from actual moments of the SAME density. An a.e. density or n_n
   convergence assumption is not added.
3. `actual_centered_price_coefficients_L1` identifies both F_n/a_n and
   R_n F_n strongly L1. Integrability is proved before testing. The real
   averaged a_n is used; it is not silently replaced by endpoint a.
4. `centeredPrice_fields_on_cell` identifies all these coefficients exactly
   with the solved finite systems. `actual_centered_price_fields_L1`
   transports their convergence to the actual (time,(x,y)) cylinder.
5. `factor_component_dual_bound` and `price_component_dual_bound` prove
   finite IBP bounds by the separate eta and centered-price energies.
   `total_dissipation_dual_split_bound` combines them with ONE D budget.
   Adding two separate bounds by total D would give an erroneous factor 2;
   the proof here does not do that.
6. `actual_total_dissipation_dual_integral_bound` integrates the genuine
   finite joint inequality on all actual time cells. The common bound is
   derived from the already solved entropy budget.
7. `actual_centered_price_dual_tendsto` and
   `actual_total_dissipation_dual_tendsto` pass all actual duals to the
   same selected limit. No gradient convergence is assumed.
8. `periodic_centered_weak_derivative_identification` is a GENERIC Riesz
   representation with its boundedness premise displayed. The ACTUAL
   `actual_centered_price_dissipation_identification` discharges that
   premise, all integrabilities, and the coefficient limits from S and L.
9. `actual_total_dissipation_identification` proves that the integral of
   the summed actual weak energies is EXACTLY the supremum over independent
   price and factor tests. `sSup_independent_dual_sum` proves the required
   supremum addition; it is not assumed.
10. `actual_total_dissipation_liminf` derives lower semicontinuity without
    even scalar energy convergence as a premise. The necessary upper
    bound/coboundedness follows from the solved entropy budget.

`limitCenteredPriceDensity_actual_quotient` and
`centered_price_energy_flux_formula` give the exact conditional-quotient and
price-energy formulas. The price result is stated in weak FLUX coordinates;
it does not pretend that a pointwise logarithmic score of a weak limiting
conditional density is already available.

## Remaining boundaries — do not overstate this result

* This is the unweighted integral over the fixed time cylinder. A single
  nonnegative compact temporal multiplier has NOT been inserted throughout
  the dual construction and identified with the same chosen derivative
  fields. Thus the remaining temporally tested hQ/hdual in
  `selected_variational_limit_with_identified_sources` are still explicit.
* The complete actual distributional entropy inequality and its global BV
  instantiation are not declared closed by this checkpoint.
* Rewriting this actual space-time price representation into all weak
  conditional p-score fields needs its own product/quotient and uniqueness
  bridge; earlier generic spatial weak-calculus results alone do not supply
  that bridge automatically.
* Original Borel scalar/score construction, expanding-torus estimates and
  passage, positive/singular applications, stochastic superposition,
  Brownian reconstruction, and the full book theorem remain unfinished.

The book and its hypotheses have not been edited. The two full-theorem
verification flags stay false. Historical status files are checkpoints;
this document supersedes their claim that the actual unweighted centered
price passage and total assembly are still open.

## Verification

Full build: `verification/build-actual-centered-price-total-dissipation.txt`.
Kernel audit: `verification/axioms-actual-centered-price-total-dissipation.txt`.
Actual theorem types: `verification/statement-actual-centered-price-total-dissipation.txt`.
The audit covers all public roots, including the new actual instantiations.
