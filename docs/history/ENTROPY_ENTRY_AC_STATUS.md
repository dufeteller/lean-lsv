> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite : [ENTROPY_ENTRY_BV_STATUS.md](ENTROPY_ENTRY_BV_STATUS.md).

# Entropy entry with L1 forcing: AC comparison stage (2026-10-26)

Exponential composition of an absolutely continuous function is derived using
a Lipschitz bound on its compact range. It is not an extra assumption about
the transformed entropy.

For H absolutely continuous on [a,b], f interval-integrable and nonnegative,

 H'+c exp(2H)<=f almost everywhere, c>0,

now implies

 H(b)<=integral_a^b f - (1/2) log(2c(b-a)).

The proof constructs F(t)=integral_a^t f, uses the actual a.e. derivative of
this AC primitive, then differentiates Z=exp(-2(H-F)). It proves Z'>=2c a.e.,
integrates using the AC fundamental theorem, and takes logarithms. There is
NO bound on H(a) and no continuity or uniform-in-time bound on f. Nonnegativity
outside the interval may be obtained by extending the source by zero.

A second theorem combines H'+c A<=f with the book's exp(2H)<=Q A, retaining
the coefficient c/Q. A third integrates the AC energy inequality exactly to
bound the dissipation integral in terms of endpoint entropies and integral f.

CRITICAL SCOPE: this is an auxiliary absolutely-continuous comparison theorem.
The actual weak entropy need only be locally BV and may have downward jumps.
Its BV extension, or an appropriate regularization/limit proof, has NOT yet
been formalized. AC is NOT silently asserted for the weak entropy, and the
original theorem's assumptions have not been replaced by AC assumptions.

Still required: BV entropy entry, actual coercivity/source assembly, original
scalar construction/realization, expanding-torus uniform estimates and limits,
positive/singular profiles, superposition/Brownian reconstruction and true
martingale. The original full weak stochastic existence theorem is NOT verified.

Logs: verification/*-entropy-entry-AC.txt.
