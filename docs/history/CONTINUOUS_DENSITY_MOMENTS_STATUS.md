> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite vérifiée : [courbe de probabilités et marginale à chaque instant](TORUS_PROBABILITY_CURVE_STATUS.md).

# Moments continus de la même densité limite

## Résultat nouvellement fermé

`actual_continuous_moment_limit` construit, pour chaque test spatial continu
périodique phi, un représentant F continu sur [0,T]. Les moments des vraies
trajectoires finies convergent UNIFORMÉMENT vers F le long de l'indice déjà
choisi dans `StrongDensityLimit`. Aucun nouvel indice ou aucune nouvelle
densité limite n'est substitué.

F est presque partout égal à l'intégrale spatiale de phi contre cette même
densité d'occupation. En zéro, F vaut exactement le couplage de la densité
initiale avec phi. La continuité des approximations à sauts n'est jamais
supposée.

## Justifications intermédiaires

- La convergence L1 des densités implique celle de leurs produits par un test
  continu, borné seulement sur le vrai cylindre compact.
- Fubini et la contraction L1 des marginales donnent la convergence des moments.
- L'instant zéro n'est retiré que dans cette identification presque partout;
  la trace ponctuelle est ensuite prouvée séparément par convergence uniforme.
- Le contrôle temporel ponctuel déjà démontré et la propriété de Cauchy L1
  donnent Cauchy uniforme. La preuve traite les deux bords de l'intervalle par
  des sous-intervalles de longueur strictement positive.
- La complétude de R construit F; son contrôle temporel prouve sa continuité.
- L'unicité de la limite L1 identifie F avec le vrai moment de la densité.

`continuousMoment` choisit ces représentants. Leur linéarité, positivité,
normalisation à un et borne par le supremum du test sont prouvées à CHAQUE
instant de [0,T], en passant à la limite dans les mêmes lois finies. Ces
propriétés ne sont pas des champs ajoutés aux données.

## Portée exacte

L'étape reste celle du tore fixé avec courbe scalaire auxiliaire lisse fournie,
comme les étapes précédentes. Aucun renforcement des hypothèses du livre
n'est présenté comme solution du théorème original: la construction scalaire
sous coefficients Borel et les limites externes restent à démontrer.

Il reste à représenter simultanément les moments par une vraie courbe de
probabilités sur le tore compact, établir sa continuité étroite, sa loi initiale
et la marginale scalaire à chaque instant. La trace initiale de CHAQUE moment
est maintenant prouvée; la trace étroite d'une courbe de lois n'est pas encore
revendiquée. Les limites sur tores croissants, les cas positifs et singuliers,
la superposition, les Browniennes et la martingale restent requis.

## Vérification

Compilation complète: 3941 tâches réussies. Audit noyau: 1096 racines LSV et
4 racines Brouwer importées, soit 1100 entrées. Seuls propext,
Classical.choice et Quot.sound sont utilisés. Aucun sorry, admit ou axiome
analytique ajouté. Les journaux sont dans verification/*continuous-density-moments.txt.
Le théorème principal d'existence faible n'est PAS encore entièrement formalisé.
