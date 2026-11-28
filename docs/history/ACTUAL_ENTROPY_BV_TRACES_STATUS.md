> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Latest checkpoint: [finite entropy coercivity](FINITE_ENTROPY_COERCIVITY_STATUS.md).

# Actual entropy BV representative and terminal trace — 2026-10-27

## Main verified result

`LSV.SelectedFiniteDensitySequence.actual_entropy_BV_and_trace` now
instantiates the general distribution-to-BV machinery with the actual
constructed entropy, full source and weak dissipation on the SAME smooth
fixed auxiliary torus and the SAME selected density limit L.

The only inputs are the already existing S, smooth auxiliary profile hg,
and strong limit L. No BV function, lower entropy bound, source/energy L1
budget, trace, or integrated inequality is assumed as an extra input.

The theorem constructs one actual dissipation representative r, one H and
one real terminal trace hT such that:

* H equals the actual conditional entropy of L.density a.e. on (0,T);
* H is locally BV on the whole open time interval and continuous from the
  right at every interior time;
* H(t) >= -log(Ly) at EVERY interior time;
* H(t) tends to the finite real hT as t tends to T from the left;
* for EVERY pair 0<s<=t<T,

      H(t)-H(s) + (1-rhoStar)/8 integral_s^t D_r <= integral_s^t G;

* the same inequality extends to t=T with H(T) replaced by the derived
  trace hT, for every 0<s<T.

D_r is the time integral of the previously identified actual weak energy
of the same p and calibrated flux F=Vp/M. The same r, H and hT work for
all times; they are not reselected for each interval.

## What was proved rather than postulated

`actual_limit_entropy_source_integrable` assembles the actual H/J/Hx
integrabilities already proved for the same L. Compact interval conditions
for the BV construction follow from these actual active-time L1 budgets.

`selected_entropy_lower` uses the exact finite marginal and mass one on
every true time cell to derive the lower bound -log(Ly), with the actual
unnormalised factor period retained. `actual_limit_entropy_lower` transfers
this bound by the already proved entropy L1 convergence, extracting an a.e.
subsequence internally. No a.e. convergence assumption is added for L.

`actual_entropy_distribution` derives the precise distributional inequality
for correctedSource = G - (1-rhoStar)/8 D_r. Product integrabilities and
compact-test localization are proved, so no integral of a nonintegrable
product is silently treated as meaningful.

`actual_entropy_BV` applies the already proved global BV construction to
these actual functions. This supplies one global interior representative
and the all-pairs integrated inequality. The a.e. lower bound is then
transferred to this right-continuous representative at every interior time.
The corrected source is integrable up to the final endpoint in this fixed
smooth auxiliary construction. The actual terminal trace and terminal
energy increment follow from these derived facts.

## Scope — remaining work

This closes the actual BV/finite-terminal-trace instantiation for the
SMOOTH FIXED auxiliary torus. It does not assert uniform bounds on growing
tori, nor a finite entropy or BV trace at the original point-mass initial
time. In particular -log(Ly) depends on the auxiliary factor period and is
not asserted to be a whole-space entropy lower bound.

Still open: the bridge from original growth and moment/score budgets to
uniform entropy entry on the growing-torus family; original Borel scalar
construction and coefficient approximation; the outer limits, positive and
singular factor applications; the full actual conditional p-score bridge
if that representation is needed; stochastic superposition, Brownian
reconstruction, and the original full stochastic theorem.

No book source or original coefficient assumption was changed. The full
original weak-existence and weak-entropy theorem flags remain false. The
fixed-torus actual BV/terminal-trace instantiation flag is now true.

## Verification

Full build: `verification/build-actual-BV-entropy-traces.txt`.
Kernel audit: `verification/axioms-actual-BV-entropy-traces.txt`.
Actual theorem types: `verification/statement-actual-BV-entropy-traces.txt`.
