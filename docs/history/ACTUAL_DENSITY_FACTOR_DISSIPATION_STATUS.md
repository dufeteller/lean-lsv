> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

> Superseded for the unweighted centered-price passage and total assembly
> by ACTUAL_CENTERED_PRICE_TOTAL_DISSIPATION_STATUS.md (2026-10-26).
> The temporal-weighted/full-theorem boundaries remain open.

# Actual weak density derivatives and factor dissipation — 2026-10-26

## Precise status: the total dissipation is NOT yet closed

For the SAME selected finite solutions and their SAME constructed
`StrongDensityLimit L`, this checkpoint constructs both spatial weak
derivatives of p in space-time and identifies the factor dissipation with
eta^2 |D_y p|^2 / p, including the density zero set. The finite centered price
identity and its dual bound are also proved from actual smooth finite data.

**The centered PRICE passage to the actual limit, the combined dissipation,
and the remaining hQ/hdual of the full entropy wrapper are still open.**
No such conclusion is supplied as a new hypothesis or declared verified.

## Actual space-time weak derivatives, not supplied data

`periodicSpaceTimeTests` contains EVERY jointly smooth real function of
(time,(price,factor)) with the two genuine spatial periods. This is not a
selected Fourier family or a separated-test class. No time boundary condition
is imposed because only spatial derivatives are being identified.
`periodicTimeTestDerivative` is the actual Frechet derivative in direction
(0,v); the slice identities connect it to the true spatial derivatives.

`periodic_space_time_fisher_identification` lifts the existing generic
weighted Riesz theorem to this test space and actual cylinder measure. Its
finite dual-bound premise is explicit in this GENERIC theorem. The ACTUAL
instantiations below discharge that premise from the solved approximations.

`coordinateFisher_dual_bound` proves finite spatial integration by parts and
completion of the square. `densityCoordinateDual_bound` integrates these true
finite inequalities over the actual time cells and uses the already derived
selected Fisher budget S.B. Strong convergence of the actual density gives
`actual_density_coordinate_dual_tendsto`, without derivative convergence or a
new a.e. density convergence premise.

`actual_density_spatial_weak_derivative L i` consequently constructs D_i p,
for BOTH price and factor coordinates, with

    integral D_i p * psi = - integral p * partial_i psi

for every smooth periodic space-time test, and integral |D_i p|^2/p finite.
The representing derivative is chosen to vanish on the zero set of p. The
same `L.density` occurs in the weak identity, energy and approximation limit.

## Actual factor dissipation identified

`factor_dissipation_dual_bound` derives

    -2 integral p_i partial_y psi - integral (p_i/eta_i^2) psi^2
        <= dissipation_i

from the finite density's actual logarithmic derivative, periodic IBP and
completion of the square. `actual_dissipation_sum_budget` derives the uniform
integrated bound from the actual solved entropy steps and source budgets.

`actual_factor_inverse_density_L1` identifies the actual inverse Fisher
weight p_i/eta_i^2 with p/eta^2, using primitive coefficient sampling and the
same strong density limit. No weighted-product convergence is postulated.

`actual_factor_dissipation_dual_bound` and
`actual_factor_dissipation_dual_tendsto` supply the finite bound and the limit
for every genuine space-time test. `actual_factor_dissipation_identification`
then constructs a weak derivative D_y p and proves EXACTLY

    integral eta^2 |D_y p|^2/p
      = sup_psi [ -2 integral p partial_y psi
                  - integral (p/eta^2) psi^2 ].

No already existing derivative, dual bound or dissipation convergence is an
input to this actual theorem. `actual_density_derivatives_and_factor_dissipation`
packages a price weak derivative and this factor weak derivative for one p;
it does not assert that a separately chosen unweighted Riesz representative
has already been identified with this weighted representative.

## Price finite identity and bound proved; actual price limit still open

For the actual finite smooth calibrated density F_i=w_i p_i, the new theorem
`calibratedDensity_centered_derivative` proves

    partial_x F_i - (S_i+ellX_i-n_i) F_i = F_i (f_i-m_i).

`calibratedDensity_centered_energy` proves its quotient-square identity with
the finite price part p_i A_i^2. `centered_price_dissipation_dual_bound` derives

    -2 integral F_i [partial_x psi + (S_i+ellX_i-n_i)psi]
      - integral (F_i/a_i) psi^2 <= dissipation_i

by actual periodic IBP and a completed square. These are finite statements,
not a claim of weak conditional quotient calculus for the limiting p.

To complete the user-requested TOTAL identification one must still:

1. Instantiate strong L1 limits for F_i/a_i and (S_i+ellX_i-n_i)F_i with the
   SAME actual flux/density; the separate moments/sources already proved do
   not by themselves prove these linear shifted dual-field limits.
2. Integrate the finite PRICE dual against the true space-time tests, pass to
   the limit and instantiate the centered space-time weighted representation.
3. Justify the limiting weak product/conditional quotient connection as
   needed to identify the price energy in the book's p-score formulation.
4. Assemble the two independent dual fields, retain their sum under the
   nonnegative temporal tests of the entropy inequality, and discharge the
   actual full hQ/hdual. The present factor-only bound is NOT that sum.
5. Only then invoke the existing actual entropy/source convergence and
   global BV/traces bridge for the complete weak entropy theorem.

## Hypothesis discipline and scope

All actual theorems concern the EXISTING auxiliary smooth fixed torus and its
already constructed strong density limit. There is no assumption of smoothness
or strict positivity of the limit density, no assumed weak derivative and no
new original coefficient hypothesis. Bounds may depend on the primitive
smoothed torus data; none is claimed uniform for the original expanding-torus
or positive/singular-factor limits. Those remain in EXISTENCE_TARGET.md.
The book has not been edited. The original full stochastic existence theorem
and actual full weak entropy/BV connection remain unverified.

Verification:
- verification/build-actual-density-factor-dissipation.txt
- verification/axioms-actual-density-factor-dissipation.txt
- verification/statement-actual-density-factor-dissipation.txt
