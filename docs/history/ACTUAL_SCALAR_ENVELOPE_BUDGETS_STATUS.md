> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite : [FACTOR_LAW_MOMENT_IDENTIFICATION_STATUS.md](FACTOR_LAW_MOMENT_IDENTIFICATION_STATUS.md).

# Actual timewise scalar-envelope budgets (2026-10-26)

The scalar-envelope conditional bounds now apply to almost every time slice.
Fubini supplies the slice mass, nonnegativity, exact price marginal and positive
q. The only moment inputs are scalar U^(beta*A) and D^(beta*B) under the ACTUAL
factor marginal r(t,y)=integral_x p(t,x,y). No primitive joint moment is input.
Envelope domination is requested only at almost every relevant time; no
condition outside the time window is imposed.

The theorem is instantiated to the SAME strong density limit of the solved
Fourier systems. All non-moment prerequisites are derived from that construction.
It does not replace the scalar product by a bound depending on a compact-torus
minimum, preserving its use in future uniform outer estimates.

The uniform consequence requires R(t)<=C only when delta<=t. It concludes
that all four conditional moments are integrable and bounded by the SAME C
at almost every such time. There is no uniform moment requirement at zero,
no exponent change and no added square moment or uniform variance lower bound.

IMPORTANT remaining bridge: r(t,y)dy must still be identified with the scalar
SDE law quantified in M3 (or the same budgets established directly). This is
not assumed implicitly. Original scalar Borel construction/scores, integrable
M4 entropy entry, expanding-torus limits, positive/singular profiles and
stochastic reconstruction remain incomplete. The original full weak stochastic
existence theorem is NOT verified.

Verification logs: verification/*-actual-scalar-envelope-budgets.txt.
