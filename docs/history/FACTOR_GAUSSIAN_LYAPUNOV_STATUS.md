> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Factor Gaussian Lyapunov calculation — 28 October 2026

The new module `LSV/FactorGaussianLyapunov.lean` derives both spatial
derivatives and the time derivative of `exp(lambda(t) U(y))` using genuine
`HasDerivAt` statements. From

    L_Y U <= C U,
    eta² (U')² <= 4 etaMax² U,
    lambda' = -C lambda - 2 etaMax² lambda², lambda >= 0,

it proves `(partial_t + L_Y) exp(lambda U) <= 0` pointwise. No derivative
of b or eta is assumed. The combined theorem uses a single set of lambda
and U data, and concludes the derivative identities and generator bound.

`FactorGaussianRiccati.lean` now constructs the explicit positive Riccati
solution for C>0 and positive initial lambda, verifies its initial value
and derivative, and proves a positive uniform lower bound on [0,T].
The positive C restriction is harmless for the generator estimate, since
its upper-bound constant may always be increased to a positive one.

`FactorPeriodicLyapunov.lean` now constructs U=1+(sin(omega*y)/omega)^2,
proves its period pi/omega, both derivatives, positivity, the uniform bounds
|U''|<=2 and |U'|²<=4U, and the upper/lower quadratic comparisons on the
centred half period. It assembles the generator bounds once b U'<=Cd U is
known. Deriving that drift bound from the original one-sided b assumption
and the coefficient approximation was an explicit remaining obligation.

`FactorPeriodicDrift.lean` now proves the drift bound directly from
`y*b <= Cd*(1+y²)` on the centred period. It proves
`0 <= U'/y <= 2`, treats y=0, and bounds b U' by a multiple of U whose
constant is independent of omega. No bound on the inward drift is used.
`factorPeriodicGaussian_generator_nonpositive` assembles this original
one-sided drift bound, eta<=etaMax, the explicit periodic U, and explicit
Riccati profile into the pointwise nonpositive generator estimate.
Passing the original drift bound through the coefficient approximation
still needs to be connected to these data.

The actual source weights are now integrable without a Gaussian-moment
premise (`ActualGaussianWeights`), and their Taylor limits hold on every
time slab. A common explicit initial bound is proved for the product
Gaussian pushed to the torus (`GaussianInitialBound`). Its transfer to
the actual initial trace displays the initial-law identity explicitly;
that identity still needs to be constructed for the growing-data family.

Still open: assembling the actual exponential balance from the finite
identities, applying nonpositivity, and constructing the original growing
coefficient/data sequence with the centered coordinate correspondence.
The actual uniform Gaussian moment is therefore not yet proved. The
Gaussian-to-inverse-moment bridge remains conditional on that moment.
