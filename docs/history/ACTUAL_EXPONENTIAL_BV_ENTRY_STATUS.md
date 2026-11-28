> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Actual exponential entropy damping and BV entry — 27 October 2026

## Verified result

`actual_entropy_BV_energy_and_entry` constructs, from the existing selected solved
family S and its actual StrongDensityLimit L, a single right-continuous entropy
representative H, the actual weak derivative dissipation representative r, Q>0,
and a finite terminal trace. It retains the original all-pairs weak-gradient
energy inequality and gives, for every 0<a<b<T,

    H(b) <= integral_a^b (|G| + c/Q)
            - (1/2) log(2 (c/(4Q)) (b-a)),   c=(1-rhoStar)/8.

It also gives the corresponding explicit bound on c integral_b^T r.timeEnergy.
Neither H(a) nor the initial entropy value is present in the entry bound.

## Proof route (and exact limitation)

1. Actual finite threshold coercivity implies exp(2 E_n)<=4+4 Q D_n.
2. The finite entropy inequalities and convergent entropy/source tests give
   convergent upper bounds for integral phi exp(2 E_n).
3. Fatou with moving bounds proves the distributional inequality

       E' + (c/(4Q)) exp(2E) <= G + c/Q.

   This does not assume uniform integrability or convergence of D_n. The
   exponential entropy integrability is proved separately by Fatou from the
   existing actual finite budgets.
4. The global BV construction and energy comparison apply. Uniqueness of
   right-continuous representatives identifies this H with the already
   constructed entropy representative carrying the genuine weak energy.
5. Its lower bound and terminal trace give the terminal dissipation estimate.

**NOT proved:** exp(2E)<=4Q*r.timeEnergy almost everywhere. Lower semicontinuity
of D_n is insufficient for that assertion. The missing direct argument is a
weak periodic fibre W1,1 estimate (including the common-null-set slicing and
conditional entropy integration), then weighted Cauchy–Schwarz for the actual
Dy. No such estimate was silently added as a premise. The present theorem
closes BV entry by an alternative route, not this direct coercivity lemma.

## Scope

The existing smooth auxiliary torus, with factor period >=1 as in the expanding
approximation, is used. No new original coefficient assumption is imposed.
Q is derived on that fixed torus; its outer uniformity under the original
scalar moment bounds is still unproved. Full original Borel/whole-space,
positive/singular and stochastic reconstruction obligations remain open.
No book source was edited.

## Verification

Full build: 4145 jobs, success. 1545 project theorem roots + 4 vendored roots
were audited, all with only propext, Classical.choice, Quot.sound.
No sorry/admit/new axiom/unsafe/native_decide in project source.
Logs: verification/{build,axioms,statement}-actual-exponential-BV-entry.txt.
