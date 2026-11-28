> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Latest checkpoint: [actual exponential entropy and BV entry](ACTUAL_EXPONENTIAL_BV_ENTRY_STATUS.md).

# Finite entropy coercivity — 27 October 2026

Three modules compile and are kernel-audited:
- `TorusEntropyCoercivity.lean`: actual fibre FTC bound, weighted Cauchy–Schwarz,
  exp(E) <= 1/Ly + sqrt(Q Ay), and exp(2E) <= 4 Q D above log 2 when Ly >= 1.
- `SelectedEntropyCoercivity.lean`: inverse-factor budget and threshold coercivity
  for the actual selected finite solved densities, on every active time cell.
- `TorusGaussianEntropyLower.lean`: subprobability-reference entropy inequality
  and E >= - integral p(y-c)^2 - log(sqrt(pi)), independent of period except
  through the explicit moment. No moment bound is assumed to have been proved.

The finite inverse-factor budget is derived from the existing smooth coefficient
profile on a FIXED torus. Its outer uniformity is not claimed. All new roots use
only propext, Classical.choice and Quot.sound; there are no proof holes.
Full build: 4140 jobs. Audited roots: 1534 project + 4 vendored = 1538.

## Next essential block
Derive conditional fibre coercivity for the actual weak density from its weak
factor derivative and moment budget. One cannot infer this from energy lower
semicontinuity alone: D_limit <= liminf D_n is the wrong direction for that
argument. Only then apply the existing BV threshold comparison to the actual
weak solution. Original scalar uniform moment realization and outer compactness,
positive/singular factors and stochastic reconstruction still remain. The full
original theorem remains unproved. No book source has been changed.
