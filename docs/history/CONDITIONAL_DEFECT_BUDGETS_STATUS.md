> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite : [TIMEWISE_CONDITIONAL_BUDGETS_STATUS.md](TIMEWISE_CONDITIONAL_BUDGETS_STATUS.md).

# Conditional defect K budgets (2026-10-26)

For K=E[V]E[1/V]-1, harmonic Jensen gives K>=0. Power Jensen for
V and 1/V gives (1+K)^beta <= E[V^beta] E[V^(-beta)], beta>=1.
Consequently K^beta has the same upper bound. Lower inverse integrability
is derived from the same primitive inverse beta moment.

The conditional version uses the probability measure actually built from p/q.
A separate proved integral identity identifies this K with the inverse
calibrated-flux formula (integral p/(V/M))/q-1. This is not a new defect.

Integrated Hölder with the original conjugate A,B yields both

 integral q (1+K)^beta <= R,  integral q K^beta <= R,
 R=(integral V^(beta*A) p)^(1/A)
   (integral (1/V)^(beta*B) p)^(1/B).

Integrability of both left sides is derived by nonnegative domination, not
assumed. The final theorem applies to the SAME constructed strong density
limit; the marginal, measurability and primitive integrability are obtained
from that construction. No second moment or uniform variance lower bound is
added. The exact primitive right side is retained for outer estimates.

Scope: these are integrated fixed-torus budgets. Uniform PER-TIME M3 bounds
and connection to the scalar SDE classes remain incomplete, as do integrable
M4 forcing/entropy entry, original Borel target/scores, expanding-torus limits,
positive/singular classes, superposition, Brownian reconstruction and true
martingale proof. The full original weak existence theorem is NOT verified.

Verification: full build and kernel audit in verification/*-conditional-defect-budgets.txt.
