> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# BV entropy entry, including downward jumps (2026-10-26)

## Proved comparison

For BV H on [a,b], interval-integrable nonnegative forcing f and dissipation
A, and the integrated energy inequality for the chosen representative,

 H(t)-H(s)+c integral_s^t A <= integral_s^t f,

coercivity exp(2H)<=Q A yields

 H(b)<=integral_a^b f -(1/2)log(2(c/Q)(b-a)).

The threshold version only requires this coercivity where H>=threshold and
concludes

 H(b)<=integral_a^b f
       +max(threshold,-(1/2)log(2(c/Q)(b-a))).

No continuity or absolute continuity of H is required. Forcing and dissipation
are only interval-integrable. Their nonnegativity is only requested locally
on the comparison interval. No initial entropy bound is requested.

## Singular parts are preserved

The integrated inequality makes H-integral f antitone. Consequently
Z=exp(-2(H-integral f)) is monotone. BV differentiability and the actual a.e.
derivative of the forcing primitive give Z'>=2c in the no-threshold branch.
For monotone Z the integral of Z' is at most Z(b)-Z(a), not necessarily equal.
This inequality retains all positive singular increments of Z caused by
negative entropy jumps and singular continuous losses. No AC chain formula
is substituted for a BV formula. Threshold crossing is treated by cases and
antitonicity, without assuming a first hitting time is attained continuously.

Measurability and integrability of exp(2H) on a compact interval are DERIVED
from BV using a constant-endpoint BV extension and its variation bound.
The a.e. derivative inequality is DERIVED by differentiating the full
monotone energy correction. It is not a substitute for control of its
singular part. Integrated energy increments and antitonicity of the full
correction are proved equivalent.

## Exact remaining connection

These theorems use the INTEGRATED/MEASURE formulation for an entropy
representative, as the book does after selecting its right-continuous BV
representative. They do NOT yet construct that representative starting
from the distributional smooth-test inequality of the Fourier limit.
That weak-test-to-representative bridge remains a formalization obligation;
its conclusion is not smuggled into a theorem about the constructed LSV
solution. No new regularity or moment hypothesis is imposed on the original
coefficients, and no completed full weak existence claim is made.

Original scalar construction/realization, uniform entropy assembly and
outer limits, positive/singular profiles and stochastic reconstruction also
remain. The full original weak stochastic existence theorem is NOT verified.

Kernel audit: verification/*-entropy-entry-BV.txt. Main roots:
LSV.entropy_entry_boundedVariation,
LSV.entropy_entry_from_energy_BV,
LSV.entropy_entry_threshold_from_energy_BV.


## Successor checkpoint

The local smooth-test-to-representative bridge described above as pending
has subsequently been proved. See DISTRIBUTION_BV_STATUS.md for its exact
interior-compact scope and remaining global/LSV construction obligations.
