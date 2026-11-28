> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite : [INTEGRATED_RATIO_BUDGETS_STATUS.md](INTEGRATED_RATIO_BUDGETS_STATUS.md).

# Exact primitive Hölder budgets (2026-10-26)

The weighted Hölder theorem is proved for a general measure by constructing
its density-weighted measure, deriving MemLp from the primitive powers, and
applying Hölder with the original conjugate real exponents A,B.

Integrated conditional Jensen is proved using the actual fibre integral
M_F=(integral Fp)/q, Fubini and domination. No abstract conditional law or
conditional estimate is supplied as an assumption. Lower weighted first
moments are derived from the higher primitive moments and integrable mass.

For beta>=1 the resulting product estimate is

  integral q M_(V^beta) M_((1/V)^beta)
  <= (integral V^(beta*A) p)^(1/A)
     (integral (1/V)^(beta*B) p)^(1/B).

The final theorem instantiates this estimate to the SAME strong density limit
of the solved fixed-torus Fourier systems. Measurability, nonnegativity,
prescribed marginal and fixed-torus weighted integrability are derived from
that construction. The right side is retained as primitive integrals for
future uniform estimates; it is not replaced by compact-torus constants.

No extra second moment, uniform variance lower bound, or change of exponent
is introduced. This is a space-time estimate, not yet the full per-time
uniform M3 estimate. The integrated ratio/K bounds, original scalar-SDE budget
connection, entropy entry with integrable M4 forcing, Borel scalar target,
outer limits, positive/singular cases and stochastic reconstruction remain.
The full weak existence theorem is NOT verified.

Validation: full build 4015 jobs; all registered roots kernel-audited using
only propext, Classical.choice and Quot.sound. See verification/report.json.
