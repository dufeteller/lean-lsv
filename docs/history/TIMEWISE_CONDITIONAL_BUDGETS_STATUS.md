> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite : [SCALAR_ENVELOPE_BUDGETS_STATUS.md](SCALAR_ENVELOPE_BUDGETS_STATUS.md).

# Timewise conditional budgets (2026-10-26)

The product measure is sliced in TIME before applying the spatial conditional
moment estimates. Fubini provides at almost every time: mass integrability,
nonnegativity, exact price marginal, positive q, and the two primitive moments.
Measurability of the slices follows from primitive Borel measurability.

At almost every time t, all four moments (positive ratio, inverse ratio,
shifted K, K) are integrable and bounded by the SPATIAL quantity

 R(t)=(integral_space V^(beta*A) p(t))^(1/A)
      (integral_space (1/V)^(beta*B) p(t))^(1/B).

This is not a space-time surrogate for the M3 budget. The separate uniform
transfer theorem proves that R(t)<=C almost everywhere gives the SAME C for
all four moments. The time measure is arbitrary, so it can be restricted to
a positive-time interval as in the original assumptions.

The timewise result is instantiated to the SAME actual constructed density,
with slice hypotheses derived from its construction. No joint solution or
conditional moment estimate is an input. Exponents remain the original beta,
A,B. No independent second moment or uniform lower variance bound is added.

Still required: deriving the uniform primitive R(t) bound from the original
scalar-factor laws/envelopes in M3, including the FP-to-admissible-scalar-SDE
bridge. Also integrable M4 forcing/entropy entry, original Borel target and
scores, expanding-torus limits, all original positive/singular profiles and
stochastic reconstruction remain incomplete. The full original weak
stochastic existence theorem is NOT verified.

Full-build and audit logs: verification/*-timewise-conditional-budgets.txt.
