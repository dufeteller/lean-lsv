> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Jalon suivant : [moments ponctuels et état commun](POINTWISE_MOMENT_TIME_STATUS.md).

# Existence d'une densité faible d'occupation sur le tore auxiliaire lisse

## Résultat construit, et non fourni en hypothèse

`SmoothPeriodicScalarCurve.exists_periodic_occupation_weak_density` part de la
courbe scalaire indépendante lisse et du profil temporel lisse des coefficients
sur un tore fixe. Il construit une densité espace-temps p intégrable, non négative
presque partout, nulle hors `(0,T]`, de masse espace-temps T.
Sa marginale de prix est q pour la mesure d'occupation. Elle satisfait :

    intégrale(beta' * phi * p) + intégrale(générateur conditionnel testé)
      + beta(0) * intégrale(phi * p_initial) = 0.

Cela vaut désormais pour CHAQUE test spatial lisse périodique phi. Les tests
temporels beta sont Lipschitz sur R, ont une dérivée continue identifiée par
HasDerivAt et vérifient beta(T)=0. Le générateur est celui des quatre vrais flux
conditionnels identifiés précédemment, et p est leur même limite construite.

Aucune densité conjointe à temps positif, sous-suite compacte, identité faible
limite ni approximation C2 n'est une donnée de ce théorème. Les systèmes finis,
leur sélection, la limite forte et le passage non linéaire sont invoqués par
leurs preuves déjà établies. La donnée conjointe g.initial est uniquement la
DENSITÉ INITIALE lisse, pas une solution conjointe à temps positif.

## Extension des tests entièrement raccordée

- Une approximation uniforme d'un noyau contrôle sa convolution contre un test
  signé borné, avec l'aire de Lebesgue Lx*Ly réelle, sans hypothèse de probabilité.
- Les bornes globales des six champs du test périodique sont dérivées. Un même
  noyau de Fourier fini approche les six champs de la convolution.
- Le rayon du noyau triangulaire et la tolérance Fourier sont construits à partir
  de epsilon. `smooth_periodic_test_fourier_jet_approximation` fournit la vraie
  approximation uniforme simultanée des six champs par un filtre Fourier fini.
- Les dérivées et les quatre poids du générateur sont linéaires sur les tests
  lisses. L'intégrabilité dérivée des vrais champs permet l'addition des intégrales.
- La représentation finie du filtre est celle déjà démontrée par séparation des
  sinus/cosinus et intégration. Ses sorties et le filtre sont lisses. Leurs
  identités faibles sont déduites des modes, pas ajoutées comme prémisses.
- `actual_weak_identity_smooth_periodic` applique le résultat de fermeture à la
  suite de filtres effectivement construite. Il ne contient plus de prémisse
  abstraite d'existence d'approximations ou d'équations approchées.

## Portée exacte et reste du théorème principal

Il s'agit du cadre AUXILIAIRE LISSE sur un TORE FIXE, avec une courbe scalaire
lisse indépendante encore donnée. Ce n'est pas le théorème général du livre
pour coefficients Borel, lois initiales générales ou point initial sur R².

Le nouveau théorème porte sur une densité d'OCCUPATION et sur des tests séparés
beta(t)*phi(x,y). Il ne construit pas encore une courbe conjointe de probabilités
étroitement continue et n'affirme pas la marginale q à chaque instant. Le terme
initial distributionnel n'est pas encore une preuve de trace initiale étroite.
L'extension aux tests temps-espace généraux peut être traitée séparément.

Restent notamment : construire la courbe de lois et sa trace, raccorder les
hypothèses et approximations originales avec tous leurs budgets, passer aux
tores croissants, traiter les facteurs positifs/singuliers à leurs exposants
inchangés, puis reconstruire les processus et les mouvements browniens et
établir les conclusions probabilistes. Le théorème complet reste non vérifié.

Aucune hypothèse ni plage de régularité du livre n'a été modifiée.
