# Formalization status

Status as of **28 November 2026**, public checkpoint **0.2.0**.

| Area | Current scope |
| --- | --- |
| Real-valued factor G0 branch, point initial state | Assembled: concrete approximations, scalar target, periodic construction, uniform estimates, whole-space density and fluxes, path law, martingale problem, Brownian reconstruction, original weak SDE, calibration and true price martingale. |
| General initial law | A separate terminal retains its stated Gaussian factor budget and the exponential price integrability needed for the true martingale conclusion. |
| Reusable results | 55 selected families, 71 representative statements audited; see the catalogue. |
| Coupled strong existence or uniqueness | Not concluded by the G0 theorem. The strong-existence and uniqueness results in the scalar modules concern the target scalar equation. |
| Heston, positive factors, E2, singular variance, finite growth budgets | Auxiliary results may exist, but these applications are not certified end to end by the present terminal. |
| Denominator regularization and numerical results | Not certified in full by the present terminal. |

## Statements to inspect

- [Main G0 theorem](LSV/Classical/OriginalCalibratedWeakExistence.lean).
- [G0 axiom audit](LSV/OriginalCalibratedWeakExistenceAudit.lean).
- [Final G0 scope and assumptions](FINAL_G0_AUDIT.md).
- [Reusable results and hypotheses](FORMALIZED_RESULTS_CATALOG.md).
- [Inventory axiom audit](LSV/FormalizedResultsInventoryAudit.lean).

The main point-state terminal constructs the solution from coefficient values,
weak derivative fields and their bounds, rather than receiving a solution or
martingale problem as a premise. Its Brownian drivers and inverse stochastic
integrals concern the same limiting construction. The price-dependent variance
is retained; no price derivative of the correlation or derivative of the drift
is introduced in the branch that does not assume them.

## Verification boundary

Current logs and source hashes are in [verification/current](verification/current/).
The reusable-results inventory predates the publication audit module itself;
its declaration count is a navigation snapshot, not an exhaustive semantic audit.

The [reference programme](WHOLE_SPACE_COMPLETION_STATUS.md) contains historical
checkpoints below its current summary. Earlier notes and audits are archived in
[docs/history](docs/history/README.md). Statements in those records about missing
steps describe their own dates and must not override this status.
