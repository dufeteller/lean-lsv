> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite : [ACTUAL_SCALAR_ENVELOPE_BUDGETS_STATUS.md](ACTUAL_SCALAR_ENVELOPE_BUDGETS_STATUS.md).

# Scalar envelope budgets (2026-10-26)

The actual factor marginal is r(y)=integral_x p(x,y), not a supplied auxiliary
law. A scalar moment integral F(y)r(y) derives integrability of F(y)p(x,y).
The equality of these two integrals is then proved by Fubini. Nonnegativity
and measurability precede this step, so no desired joint moment is assumed.

For factor-only Borel envelopes U,D with V<=U and 1/V<=D, real nonnegative
powers preserve domination. Thus the primitive joint beta*A and beta*B
moments and their integrability follow from the scalar envelope moments.
The exact product is bounded with constant one and unchanged exponents.

Combining this with the preceding conditional Jensen/Hölder construction
proves all four ratio/K budgets with right side

 (integral U^(beta*A) r)^(1/A) (integral D^(beta*B) r)^(1/B).

No primitive joint moment or conditional K moment is an input to this final
statement. Lower moments are derived. V can depend on the price coordinate.
No constant lower bound or square moment is introduced.

Scope is the scalar MARGINAL DENSITY. The original M3 assumption quantifies
over global scalar SDE solutions. Identification with an admissible scalar
SDE law (or a direct derivation of the same budgets) remains required. This
checkpoint does NOT close that bridge, nor the expanding-torus estimates,
integrable-source entropy entry, original Borel scalar target/scores,
positive/singular profiles or stochastic reconstruction. The original full
weak existence theorem remains unverified.

Verification logs: verification/*-scalar-envelope-budgets.txt.
