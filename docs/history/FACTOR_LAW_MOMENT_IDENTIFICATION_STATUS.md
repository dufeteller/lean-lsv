> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite : [LOCAL_M4_SOURCE_BUDGETS_STATUS.md](LOCAL_M4_SOURCE_BUDGETS_STATUS.md).

# Factor law moment identification (2026-10-26)

Equality of the actual time-torus occupation measures is localized on every
Borel TIME set. Uniqueness of nonnegative integrals then proves, for each
Borel nonnegative physical envelope U(t,y), equality at almost every time:

 integral U(t,physical_rep(z)) factorLaw_t(dz)
 = integral_rectangle ofReal(p(t,x,y))*U(t,y).

The equality is ENNReal-valued, permits infinity, and is not deduced by
intersecting uncountably many test-dependent exceptional sets.

If the actual law moment is finite, the density-weighted real integrability
is derived before invoking Fubini or any real-integral formula. It follows
that the scalar marginal moment is genuinely integrable and has exactly the
same value (toReal of the nonnegative law moment). No real-integral default
at infinity is used.

The four timewise conditional budgets are now derived directly from finite
U^(beta*A), D^(beta*B) moments under the SAME continuous factor law. A uniform
product bound after delta transfers the same constant, without requiring a
uniform budget at time zero. Primitive joint and scalar-density moments are
NOT inputs to this final theorem.

Remaining distinction: this continuous factor law solves the scalar weak
Fokker-Planck equation, but has not yet been realized by the global scalar
SDE process quantified in original M3. That SDE realization (or direct
original-class budgets) remains. Original scalar Borel target/scores,
integrable M4 entropy entry, expanding-torus limits, positive/singular classes,
full superposition/Brownian reconstruction and true martingale also remain.
The full original weak stochastic existence theorem is NOT verified.

Logs: verification/*-factor-law-moment-identification.txt.
