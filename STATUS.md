# Formalization status

Status as of **4 November 2026**. This is a research project in progress,
not a completed formal verification of the book or the global LSV theorem.

| Programme | Current status |
| --- | --- |
| Points 1–13: real-valued factor branch G0 | Completed under the branch's stated hypotheses. This includes the scalar model, concrete approximations, periodic construction, entropy and moment estimates, global compactness, nonlinear flux identification, Sobolev regularity and the global Fokker–Planck solution. |
| Point 14: global stochastic reconstruction | Open. Regularized, localized SDEs, their Brownian drivers, killed laws and occupations, and stopped Dynkin identities are constructed. The original unlocalized, unregularized LSV process is not yet obtained. |
| Point 15: unified theorem and applications | Open. The restricted budgets and applications, including Heston, E2 and singular variance, still require complete instantiation and assembly. |

## Immediate obstacle

The missing estimate is convergence to zero of the **sum of the actual
interior adjoint Euler residuals in L1**. Small weak errors against smooth
tests alone do not establish this estimate.

The Gaussian reference curve already has a strong L1 time equation,
W2,1 continuity, actual spatial jets and an identified adjoint source.
Temporal freezing and the exterior-entry error are controlled. The interior
spatial consistency estimate remains open.

The passage from the discrete killed chain to continuous killed-law
comparison is proved **conditional on the positive-defect sums tending to
zero**. This condition remains an explicit intermediate premise; it is not
an additional hypothesis of the intended theorem.

## What follows

1. Establish that consistency estimate and discharge the comparison premise.
2. Prove tightness while removing localization and regularization, construct
   the global path law, and identify its marginals and martingale problem.
3. Assemble the original LSV SDE, conditional expectation, calibration and
   true price martingale for those same processes.
4. Supply the exact M1–M5 budgets for the unified branches, preserving their
   hypotheses and exponent ranges, then audit the final assembled theorems.

The generic Lr duality and weak root-chain tools are available. Their
existence does not by itself complete the applications. In particular,
Heston under ν > 1 and its stated regularity range are not yet fully
formalized end to end.

The [detailed programme](WHOLE_SPACE_COMPLETION_STATUS.md) records the
statement-level boundaries. Historical checkpoints describe earlier states;
they should not be read as the current status. Audit reports certify their
listed statements and snapshots, not the completion of the remaining work.
