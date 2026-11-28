> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite : [CONDITIONAL_DEFECT_BUDGETS_STATUS.md](CONDITIONAL_DEFECT_BUDGETS_STATUS.md).

# Integrated calibrated ratio budgets (2026-10-26)

The normalized-density integrability rule now holds in both directions,
derived from the measure with density p/q. Conditional ratio estimates
therefore provide actual fibre integrability and fibre bounds against p.

A nonnegative-fibre-majorant lemma derives joint integrability BEFORE Fubini.
Applying it twice proves both

 integral (V/M)^beta p <= R,
 integral ((V/M)^(-1))^beta p <= R,
 R=(integral V^(beta*A) p)^(1/A)
   (integral (1/V)^(beta*B) p)^(1/B).

A,B are the original conjugate exponents and beta>=1 is real. The lower
primitive beta and first moments are deduced from these same higher moments
and the integrability of p. No extra square moment or uniform positive lower
bound on V or M is assumed. The conditional moment M is the actual fibre
integral quotient, not a supplied conditional field or assumed estimate.

The final theorem applies to the SAME constructed strong density limit of
fixed-torus Fourier systems. All prerequisites, including measurability,
nonnegativity, prescribed marginal and primitive integrability, are derived
from the construction and smooth fixed-torus coefficient data. R is retained
as the exact primitive integral expression for subsequent uniform estimates.

Still incomplete: K moments and uniform per-time M3 bounds, scalar FP to
admissible global scalar SDE connection, integrable-source entropy entry,
original Borel scalar target, expanding-torus limits, all original positive
and singular cases, and stochastic reconstruction. No claim that the full
weak stochastic existence theorem is verified.

Verification logs: verification/build-integrated-ratio-budgets.txt,
verification/axioms-integrated-ratio-budgets.txt,
verification/statement-integrated-ratio-budgets.txt.
