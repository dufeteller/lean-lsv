> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Global entropy representative, endpoint traces and actual Fourier estimates

Checkpoint: 2026-10-26. Book sources unchanged.

## Global representative: proved

`distribution_entropy_global_BV` starts from local L1 entropy/source data
and the genuine nonnegative smooth-test distributional inequality on (l,T).
It constructs ONE a.e.-equal, right-continuous, locally BV representative H
on the entire open interval. Its integrated inequality holds for EVERY
interior pair s<=t. No BV representative or integrated inequality is an input.

Construction: a countable interior exhaustion, local representatives derived
by positive mollification, uniqueness on overlaps, and gluing. The a.e.
identity is obtained from a countable intersection of full-measure sets.
`distribution_energy_global_BV` retains c integral A, and
`global_entropy_BV_threshold_comparison` applies the prior BV comparison to
the SAME representative for every pair of comparison times.

## Endpoints: proved with the correct scope

`distribution_entropy_global_with_terminal_trace` adds the already relevant
positive-time endpoint budget: D is L1 on [u,T] for every u>l. An a.e. lower
bound of E is transferred to H by right continuity, not assumed pointwise.
It derives a UNIQUE finite terminal trace hT. Assigning H(T)=hT gives:

- continuity from the left at T;
- BV on every [delta,T], delta>l;
- integrated increments for every l<s<=t<=T, including t=T.

The closed-interval BV property is proved from the antitone correction and
the L1 primitive; it is not inferred merely from local BV.

For energy form use D=f-cA, whose endpoint integrability follows when f and A
are L1 on [u,T], as in the book's positive-time estimates. This checkpoint
does not independently establish those estimates for every original LSV
coefficient class.

No finite initial entropy trace or source integrability at l is imposed.
The global correction uses an INTERIOR primitive base point. Its endpoint
traces exist in EReal, so +infinity is allowed. Without source integrability
at l, this is a trace of the corrected entropy; we do NOT assert a finite
trace, or even a trace, of uncorrected H at l. The initial probability-law
trace is a separate assertion of the construction, not an entropy value.
`initial_entropy_trace_may_diverge` records that interior monotonicity alone
cannot ensure a finite initial trace.

## Raccord to actual LSV approximations: concrete advances

For the actual `FiniteFourierTrajectory` objects and the same
`SelectedFiniteDensitySequence` constructed earlier:

1. Derive the one-step entropy increment from the actual solved steps,
   dropping only the nonnegative H4 penalty.
2. Derive integration by parts in time, including BOTH endpoint terms.
   Interior compact tests kill these terms without a uniform initial
   entropy bound.
3. Bound the time-test quadrature error using TOTAL L1 mass of dissipation
   and source, never a pointwise dissipation bound.
4. Derive the uniform total entropy source plus dissipation budget for
   the selected trajectories from the original smooth fixed-torus source
   envelopes, entropy lower bound, probability marginals and telescoping.
5. `selected_entropy_distribution_estimate` gives the actual tested
   inequality with residual <= K_phi*tau_n*C. Smooth compact tests are
   proved Lipschitz internally. `selected_entropy_residual_tendsto` proves
   that this error tends to zero on the actual time meshes.
6. `selected_entropy_variational_test_limit` connects this to the SAME
   constructed density subsequence, using the pre-existing variational
   lower-semicontinuity theorem. Its entropy/source and dual-field test
   convergence inputs are EXPLICIT analytic obligations, not proved there.

The constant C in this section is uniform across Fourier dimension, time
mesh and diagonal penalty on ONE smooth fixed torus. It is NOT claimed
uniform across expanding tori or nonsmooth coefficient approximations.

## Remaining gap — do not hide it

The end-to-end instantiation for the actual weak LSV density is NOT yet
closed. In particular, strong L1 density convergence is available, but the
nonlinear entropy/source test convergences and identification of the limiting
variational dissipation must still be instantiated for this actual selected
family, and then for the outer approximations. The existing generic Vitali,
weighted-product and weak-dissipation lemmas do not by themselves constitute
that instantiation.

Thus the GLOBAL SCALAR BV/TRACES theorem and the ACTUAL FINITE approximation
entropy residual are verified. Their final analytic connection at the actual
LSV weak limit remains open. No new regularity assumption on original book
coefficients has been silently introduced to bypass it. The unchanged unified
stochastic existence theorem remains incomplete in Lean.

## Verification

Full project: verification/build-global-BV-traces.txt.
Kernel roots: verification/axioms-global-BV-traces.txt.
Exact statements: verification/statement-global-BV-traces.txt.
No sorry/admit, new analytic axioms, unsafe proof or native_decide.


## Successor checkpoint

The entropy convergence input for the actual selected density limit and its
H-source convergence have now been discharged. See
ACTUAL_ENTROPY_IDENTIFICATION_STATUS.md for the exact scope and remaining
J/Hx and variational-dissipation identifications.
