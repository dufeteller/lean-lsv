> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Actual law moment evolution — 28 October 2026

The module `ContinuousWeakMomentEvolution` derives the all-interior-pairs
integrated inequality and equality from the distributional equation for
the SAME continuous moment. It also derives monotonicity when the source
is nonpositive, using the previously proved global BV representation and
uniqueness of right-continuous representatives.

The module `ActualMomentEvolution` instantiates the equality on the actual
constructed torus probability curve. For every continuous torus observable
whose periodic physical lift is smooth, it proves

    M(t)-M(s) = integral_s^t integral L_x phi d mu_x dx

for every 0<s<=t<T. The continuity of M is derived from narrow continuity.
The generator's time integrability is derived from the actual law occupation
measure and the previously proved flux integrability. Local absolute
continuity of M is then proved by comparison with its integral primitive.
No classical time derivative of the density is assumed.

The evolution formula now includes the actual initial and terminal times.
It is extended by continuity from the interior using the integrable source
primitive. Full absolute continuity on [0,T] and identification of the
moment derivative a.e. on [0,T] follow.

`ActualTimeDependentMoment` proves the chain rule for alpha(t)*h(z),
including its endpoint terms on [0,T], and finite sums of separable tests
on interior intervals. Source integrability and all chain rules are
derived from the same actual law and generator.

`ExponentialTestApproximation` now constructs the actual Taylor polynomials
and proves their derivative shift formula, uniform convergence on bounded
sets by a factorial majorant, uniform convergence of their composed jets
under bounded chain-rule coefficients, and their exact finite separable
expansion. All temporal and spatial derivative formulas refer to the same
approximants; none are premises. These are analytic approximation lemmas,
not yet an application to the actual law.

`FactorGaussianRiccati` now proves smoothness on [0,T] and absolute
continuity of every Taylor time coefficient there. `ActualACTimeTest`
extends the actual finite-test identity to locally absolutely continuous
time coefficients, at any pair in [0,T], and instantiates it with those
Riccati coefficients. Global C1 across a negative-time pole is not assumed.

`ExponentialIntegralConvergence` derives the common majorant for Taylor
polynomials and proves convergence under any integrable weight, including
the two jets in an unbounded generator source. `ActualExponentialMoments`
identifies the endpoint polynomials with the finite moments of the SAME
actual law and proves their convergence to its exponential expectation.
All integrability premises at those endpoints are derived by compactness.

`FactorGeneratorPowers` now proves the genuine generator of every power,
including orders zero and one, finite-sum linearity, and the exact two-jet
formula. It identifies the full pointwise Taylor source (time plus actual
joint generator) using a single primitive factor test. It also proves the
Taylor evolution identity for the actual law with the Riccati coefficients,
including the initial trace. These parts are no longer open.

`ExponentialMomentPassage` proves a general Taylor-to-exponential balance:
endpoint convergence and source convergence are conclusions of bounded
exponents and integrable source weights, not premises. It proves that a
nonpositive limiting source gives nonincrease (finite Taylor generators
need not have that sign). It then proves the Gaussian comparison with
the explicit common exponent `(2/pi)^2 * factorRiccati C eta l0 T`.
The exponent does not depend on the period. These are general analytic
lemmas; their source-integrability and balance premises must still be
discharged for the actual occupation measure. They must not be mistaken
for a completed actual-law Gaussian theorem.

`ActualGaussianWeights` now discharges integrability of BOTH actual source
weights under `lawOccupation hg L`. It uses the existing density/law
transfer and compact-cylinder integrability; it does NOT use a Gaussian
moment. A globally continuous Riccati extension agrees with the original
profile at all nonnegative times, so the negative-time pole is immaterial.
Taylor-source convergence is instantiated with this actual occupation
measure, both globally and on every time slab. The equality between a
time-slab occupation integral and the iterated law interval integral is
proved, including at the initial endpoint.

`GaussianInitialBound` proves the standard Gaussian quarter-square
exponential integral and a common bound for variance epsilon <= 1/4.
Choosing the free Lyapunov parameter lambda(0)=1/2 gives the constant
`exp(1/2+y0^2) / sqrt(2*pi) * sqrt(pi/(1/4))`, independent of the period
and epsilon. It proves the same estimate after pushing BOTH Gaussian
coordinates to the torus. `actual_gaussian_initial_bound` transfers the
bound via the actual initial trace, conditional on the EXPLICIT identity
of the selected initial torus law with that Gaussian pushforward.
That data identity is not yet constructed for a growing sequence.

The finite pointwise source identification is now integrated in
`ActualGaussianBalance`. The actual exponential balance on every closed
subinterval of [0,T] and nonincrease under primitive generator bounds are
proved. `ActualUniformGaussian` constructs the centered periodic test,
derives its generator bounds, and proves a common Gaussian estimate for
families of actual constructed torus laws. The coordinate translation to
[0,L] is explicit. `GeneralInitialGaussian` handles a general initial law
with the book's Gaussian moment and transfers the estimate to the actual
occupation density. No Gaussian bound or exponential balance is supplied
as a premise of these results.

The original coefficient/data family is still not fully constructed.
`ConcreteDriftApproximation` supplies the zero time extension, concrete
cutoff/convolution of the Borel drift, smoothness, uniform G0 and one-sided
bounds, almost-everywhere convergence, and vanishing near the future joins.
The other coefficients, periodizations, scalar curve and compatible
initial densities remain to be built. In particular the explicit initial
law equality in the Gaussian theorems is still a construction obligation.
The whole-space stochastic theorem is NOT yet proved. See
`WHOLE_SPACE_COMPLETION_STATUS.md` for the current six-part dependency map.
