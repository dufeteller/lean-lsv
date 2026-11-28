# Reading and verification guide

## Understanding the result

1. Start with the [current scope](../STATUS.md).
2. Read the [main theorem](../LSV/Classical/OriginalCalibratedWeakExistence.lean)
   and its definitions, then the [hypothesis and conclusion audit](../FINAL_G0_AUDIT.md).
3. Use the [result catalogue](../FORMALIZED_RESULTS_CATALOG.md) to navigate the
   supporting mathematics. Every selected family includes its actual premises.

## Following the construction

The proof goes from coefficient approximation and the scalar diffusion to
positive finite periodic systems, entropy and moment estimates, compactness,
nonlinear flux identification, continuous laws, a martingale problem and
Brownian reconstruction. The exact module dependencies are imported in
[`LSV.lean`](../LSV.lean); `LSV/Classical/` connects these constructions to
the original coefficient assumptions.

Do not infer an unconditional application from an abstract interface alone.
The final terminal and its audit are the entry points for the assembled G0 result.

## Reusing mathematics

The [catalogue](../FORMALIZED_RESULTS_CATALOG.md),
[declaration index](../FORMALIZED_DECLARATIONS.csv) and
[selection metadata](../FORMALIZED_RESULTS_SELECTION.json) are complementary:
the first explains statements, the second locates technical declarations, and
the third records the selected families in machine-readable form.

Some general lemmas still live in an LSV namespace or depend on the project's
definitions. Their extraction into a standalone library requires checking those
interfaces; no claim of Mathlib contribution readiness is made here.

## Reproducing checks

Follow the [build instructions](../README.md#build-and-verify), then consult
[verification records](../verification/README.md). Historical material is in
[history](history/README.md), separate from the current status.
