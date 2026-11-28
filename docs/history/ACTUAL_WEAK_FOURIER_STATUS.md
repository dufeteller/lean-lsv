> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Jalon suivant : [fermeture des tests et dérivées de convolution](WEAK_TEST_CLOSURE_STATUS.md).

# Identité faible de la limite construite : tous les modes de Fourier

## Résultat réellement obtenu

`SelectedFiniteDensitySequence.actual_weak_identity_all_fourier` démontre :

    intégrale(beta' * phi * p) + intégrale(générateur limite testé)
      + beta(0) * intégrale(phi * p_initial) = 0,

pour CHAQUE mode réel phi = cos ou sin, avec fréquences entières quelconques.
La densité p est le même `StrongDensityLimit`, extrait des systèmes résolus,
que celui utilisé pour identifier les quatre flux conditionnels non linéaires.
L'identité faible n'est pas un champ de cette structure, et n'est pas fournie
comme hypothèse au théorème.

Le cadre reste le tore auxiliaire lisse et la courbe scalaire indépendante déjà
utilisée dans la construction. Il ne remplace pas les hypothèses Borel du livre.

## Raccords démontrés

- Fubini et la réassociation des mesures donnent l'égalité entre les intégrales
  du cylindre actif et les véritables intégrales temporelles des moments.
- Les extensions nulles éliminent exactement le complément de `(0,T]`.
- Sur chaque cellule, l'intégration par parties périodique identifie le moment
  du noyau faible avec le moment du véritable opérateur du système résolu.
- La convergence forte de la densité donne la convergence du terme beta' phi p,
  sur la même extraction que celle des flux. Les intégrabilités sont démontrées.
- Pour les modes factoriels non nuls, le résidu temporel déjà démontré se raccorde
  ainsi aux deux intégrales limites et à la densité initiale effective.
- Les tests scalaires utilisent la fermeture exacte de la marginale : leur
  incrément est déduit de `scalar_step`, via `operator_marginal` et l'annulation
  de la marginale du résidu. Aucune équation Galerkin scalaire ni pénalisation
  scalaire n'est inventée. Leur résidu est exactement l'erreur de quadrature.
- La séparation selon la fréquence factorielle donne l'identité pour TOUS les
  modes de Fourier, y compris le mode constant.

Les tests temporels sont Lipschitz sur R, avec dérivée continue représentée par
HasDerivAt, et s'annulent en T. Cela concerne les tests, pas les coefficients.

## Ce qui reste à démontrer

Cette identité pour tous les modes n'est pas encore l'existence périodique
complète dans sa formulation finale. Il reste l'extension aux tests spatiaux
lisses périodiques avec contrôle C2 (et aux tests temps-espace voulus), puis la
construction de la courbe de lois étroitement continue et sa trace initiale.
La présence du terme initial dans l'identité distributionnelle ne doit pas être
présentée comme une preuve déjà achevée de cette continuité étroite.

Les hypothèses originales, la construction scalaire Borel et les scores, les
limites sur tores croissants avec tous les budgets/exposants du théorème général,
ainsi que la reconstruction stochastique restent nécessaires.
Aucune hypothèse ni conclusion du livre n'a été modifiée pour ce jalon.
