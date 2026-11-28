> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Distributional inequality to BV entropy representatives — 2026-10-26

## Exact verified statement

Let u<a<=b<v. On [u,v], E is L1 and A,f are interval-integrable.
For every nonnegative smooth compact test phi supported in (u,v), assume
only the distributional estimate supplied by an approximation:

 - integral E phi' + c integral A phi <= integral f phi.

`approximation_energy_BV_representatives` constructs, for every approximation
index n, an a.e.-equal representative H_n on [a,b]. This representative is
BV and right-continuous there and satisfies, for EVERY a<=s<=t<=b,

 H_n(t)-H_n(s)+c integral_s^t A_n <= integral_s^t f_n.

Neither BV, integrated increments, entropy continuity nor AC entropy is an
input. No new coefficient hypothesis, uniform pointwise source bound,
initial entropy bound or time derivative of coefficients has been introduced.
The scalar assumptions are local integrability and the distributional
inequality; their actual derivation for each book construction remains a
separate obligation, not an implicit premise about the original coefficients.

## Derivation, rather than assumed flux or representative formulas

1. Positive normalized smooth mollifiers and reflected compact tests imply
   a nonpositive derivative of localized convolutions.
2. Approximate-identity convergence gives ONE full-measure set on which
   the original corrected entropy is antitone. No uncountable intersection
   of test-dependent null sets occurs.
3. Antitone extension, followed by the right limit, constructs an actual
   right-continuous BV representative.
4. Integration by parts for P(t)=integral_u^t (f-cA) is derived from L1
   data using its absolutely continuous primitive and a.e. derivative.
5. Adding P back yields BV entropy and integrated increments at all pairs.
   Both downward jumps and singular continuous losses are allowed.
6. Right-continuous representatives of the same a.e. class agree before
   the right endpoint (`right_continuous_representative_unique`). This proves
   compatibility on interior overlaps of the constructed compact intervals.

## Precise boundary of this checkpoint

The construction is on arbitrary compact intervals strictly inside the time
open domain. It does not assign a distributionally determined value at time
zero or at the final endpoint; such a value requires a chosen trace.
Compatibility on overlaps is proved; a packaged single global representative
on the entire open interval has not yet been assembled in Lean.

The family wrapper starts from each approximation's actual scalar
smooth-test inequality. It does not yet instantiate those inputs from the
complete LSV construction or prove all its remaining uniform outer-limit
estimates. The unchanged unified stochastic existence theorem remains open
in the formal project. This checkpoint is not a claim of its completion.

## Verification

Full project: verification/build-distribution-BV.txt (4067 jobs).
Kernel roots: verification/axioms-distribution-BV.txt.
Exact statements: verification/statement-distribution-BV.txt.
No sorry/admit, new analytic axioms, unsafe proof or native_decide.
Book sources have not been edited.


## Successor checkpoint

Global gluing and endpoint trace/extension theorems have now been verified;
see GLOBAL_BV_TRACES_STATUS.md. It also records the actual finite Fourier
entropy residual and the precise remaining nonlinear weak-limit connection.
