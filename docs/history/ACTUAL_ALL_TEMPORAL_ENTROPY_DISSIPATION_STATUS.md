> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

> The fixed smooth torus BV/terminal-trace instantiation listed below
> as remaining is now verified. See ACTUAL_ENTROPY_BV_TRACES_STATUS.md
> (2026-10-27). Original uniform/outer/stochastic tasks remain open.

# Actual entropy and dissipation for all temporal tests — 2026-10-26

## Result and exact scope

The fixed smooth auxiliary torus entropy passage is now closed with the SAME
constructed density and ONE pair of actual weak derivative fields for ALL
nonnegative smooth compact temporal tests in (0,T).

Main entry point:

    LSV.SelectedFiniteDensitySequence.actual_entropy_dissipation_all_time_tests

Its only actual inputs are the existing selected solved sequence S, its
existing smooth primitive time profile hg, and its existing strong limit L.
It constructs Dx and Dy BEFORE quantifying over temporal tests. They satisfy

    Dx = weak partial_x F,    Dy = weak partial_y p,
    F = V p / M,             M = integral_y(V p)/q,
    R = q_x/q + ell_x - n,   n = integral_y(F ell_x)/q.

All these objects refer to the SAME L.density. The chosen derivatives vanish
on the zero sets of F and p respectively. The actual dissipation is

    D(t,x,y) = a (Dx - R F)^2/F + eta^2 Dy^2/p.

For EVERY phi in C_c^infinity((0,T)) with phi >= 0, the theorem proves actual
integrability of phi D and

    - integral phi'(t) E(t) dt
      + (1-rhoStar)/8 integral phi(t) D(t,x,y) dt dx dy
      <= integral phi(t) G(t) dt.

E is the already identified conditional entropy of p and G is the already
identified full H/J/Hx source of that same density. There is no assumed
entropy/source convergence or dual convergence/bound in this actual theorem.
The 1/8 coefficient is the coefficient of the previously proved selected
variational entropy passage, not a new claim of the sharper finite constant.

`DissipationRepresentative.entropy_temporal_integral` also gives the usual
one-dimensional time-integral form, with D_time(t)=integral_xy D. Its temporal
integrability and Fubini identity are proved from the actual energy.

## Why the representative is the same for every test

A fresh weighted Riesz representative is NOT chosen for each phi.

1. `actual_total_dissipation_time_dual` proves the finite common dual
   inequality a.e. in time before a time weight is chosen. This is a
   refactoring of the already proved actual finite-cell IBP inequality.
2. `actual_weighted_dual_entropy_bound` multiplies this genuine inequality
   by phi >= 0 and integrates it, with integrability and support localization
   proved. `actual_weighted_dual_tendsto` derives convergence of the weighted
   actual duals from all five already identified coefficient L1 limits.
3. `actual_entropy_weighted_variational` consequently discharges BOTH former
   hQ and hdual parameters of the generic entropy-limit wrapper. Those
   parameters remain only in the reusable GENERIC wrapper.
4. `periodicTemporalMul` multiplies actual smooth periodic space-time tests
   by phi(t); its spatial derivatives are proved to be phi times the
   original derivatives. It introduces no temporal derivative of an LSV
   coefficient, density, conditional moment, or variance.
5. The unweighted actual construction supplies one result package
   `DissipationRepresentative`. Its existence is DERIVED from the already
   verified actual price and factor representations. It is not a new
   hypothesis of the main theorem.
6. `represented_weighted_dual_integral` tests these SAME weak derivatives
   against phi(t) psi(t,x,y). It identifies the weighted actual dual with
   the quadratic dual of those very fields.
7. `weighted_dual_localization` proves a general localization principle.
   If E=sup Q and the completed-square gaps are nonnegative, then a weight
   0 <= phi <= C satisfies

       0 <= E_phi - Q_phi(psi) <= C (E - Q(psi)).

   Approximating the unweighted supremum makes the weighted error tend to
   zero as well. The bound C is derived from continuity on the actual
   cylinder. This works also when phi vanishes or is identically zero.
   No smooth square root of phi, density of smooth tests in a weighted
   space, or uniqueness assumption for weighted representatives is used.
8. `weighted_energy_identification` therefore proves that the weighted
   supremum is EXACTLY the integral of phi times the same actual energy.
   `entropy_all_time_tests` and the main theorem substitute this equality
   into the actual entropy inequality.

The five-coefficient `PeriodicDissipationDualData` package is constructed
from already proved integrabilities in `finiteDualData` and `limitDualData`.
It does not hide a weak derivative, entropy inequality, dual bound or limit
inside new model data. The exported actual theorem has none of these as a
premise.

## Remaining boundaries

This closes the **fixed smooth auxiliary torus** entropy/dissipation
connection. It does NOT establish the original unified stochastic theorem.
In particular the following remain separate work:

* instantiating the global BV/traces machinery with the actual limit and
  its full original growth/entry estimates;
* the original Borel scalar target and scalar score construction;
* original coefficient smoothing and uniform estimates/passage on expanding
  tori, including positive/singular factor ranges;
* the full actual space-time conditional p-score/product/quotient bridge
  if that score formulation is used instead of the present flux formulation;
* stochastic superposition, Brownian reconstruction and the martingale result.

No book source or original coefficient hypothesis has been modified.
The full original weak-existence and full original weak-entropy verification
flags remain false. The new fixed-torus all-temporal-tests flag is true.
Historical status files are superseded where they list this fixed-torus
weighted dissipation step as still open.

## Verification

Full build: `verification/build-actual-all-temporal-entropy-dissipation.txt`.
Kernel audit: `verification/axioms-actual-all-temporal-entropy-dissipation.txt`.
Actual statement types: `verification/statement-actual-all-temporal-entropy-dissipation.txt`.
All public roots are audited; private helper proofs are included transitively.
