# Audit du terminal d'existence faible calibrée G0

Date : 28 novembre 2026. Périmètre : programme courant en sept points,
branche fondamentale réelle G0 avec variance normalisée v=exp(ell).

## Terminal et portée

`original_calibrated_weak_existence_point`, dans
[OriginalCalibratedWeakExistence.lean](LSV/Classical/OriginalCalibratedWeakExistence.lean),
quantifie les valeurs originales `d`, T>0, le point initial z0, les champs
de dérivées faibles et leurs bornes. Son résultat construit C,H,S et
`CalibratedSDEConclusions C H S`. Il ne prend ni courbe de lois, ni densité,
ni flux, ni loi de trajectoires, ni solution scalaire, ni martingale,
ni conducteur brownien, ni intégrale stochastique en hypothèse.

Le théorème à loi initiale générale conserve le budget gaussien du facteur
et demande un premier moment exponentiel du prix uniquement pour conclure
que le prix est une vraie martingale. Le terminal ponctuel prouve ces deux
intégrabilités par `integrable_dirac`. Il ne demande aucun moment initial
supplémentaire. Les conditions initiales générales suffisantes du chapitre 4
du livre impliquent ces budgets ; le résultat formel n'en exige pas davantage.

## Correspondance des hypothèses

Comparaison avec `output/lsv-book-zenodo/chapters/04-existence-landscape.tex`,
profil H1--H5 :

| Hypothèse | Entrée formelle vérifiée |
| --- | --- |
| a borélien, positif et borné ; deux dérivées spatiales faibles bornées | `OriginalLSVCoefficientValues`, D, DD, `hb`, `hsec` |
| Représentant spatial de a | `hc` demande seulement la continuité spatiale presque partout en temps, conséquence du représentant C1,1 du livre |
| eta positive et bornée, inverse et dérivée en G0 | `eta_bounds`, `eta_inverse_growth`, `ClassicalSourceDerivatives.etaY_*` |
| b borélienne, G0 et croissance unilatérale | `b_growth`, `b_one_sided` ; aucune dérivée de b |
| ell(t,x,y) subquadratique en y, dérivées x et y en G0 | `ell_subquadratic`, `ellX_*`, `ellY_*` ; dépendance en x conservée |
| rho borélienne et strictement bornée par 1, dérivée y en G0 | `rho_bound`, `rhoY_*` ; aucune dérivée de rho en x |
| Absence de régularité temporelle | aucune dérivée temporelle dans la signature |
| Point initial | mesure de Dirac construite dans le terminal |

`ClassicalSourceDerivatives` est un nom historique : ses champs de
dérivées sont faibles, et non des dérivées classiques supplémentaires.
La normalisation déterministe du livre est effectuée en amont ; aucun
énoncé de cette clôture ne concerne une régularisation additive du dénominateur.

## Obligations du programme

| Point | Preuve et contrôle de clôture |
| --- | --- |
| 1. Dérives arrêtées et initiales | Les budgets physiques temps-loi sont déduits de l'occupation. `original_whole_space_sde` n'impose aucun moment du prix initial. Les résultats précédents d'oscillation et de tension sont dans sa dépendance transitive. |
| 2. Trajectoires complètes | La construction globale puis les sorties spatiales sont utilisées par `exists_global_path_law_original_covariance_martingales`. Aucun problème de martingale limite n'est fourni à l'entrée du terminal source. |
| 3. Loi globale, marginales, occupation, trace | `OriginalCovariancePathLaw` porte ces égalités pour une même loi ; `OriginalSDEPathLaw.covarianceLaw` conserve cet objet dans la solution finale. |
| 4. Générateur original et compensateurs | `covariance_local` porte les intégrales des trois vrais coefficients, dérivées des tests compacts et du retrait des dérives ; aucune identité quadratique n'est une prémisse du terminal source. |
| 5. Browniens et EDS | `exists_original_positive_bracket_drivers`, `exists_original_global_brownian_reconstruction`, `original_whole_space_sde` ; adaptation, intégrabilité des dérives et équations simultanées en temps sont explicites dans `OriginalSDEPathLaw`. |
| 6. Théorème principal G0 | `original_calibrated_weak_existence_point` assemble le véritable M, le quotient dans l'EDS, la calibration, les racines faibles et la vraie martingale pour les mêmes C,H,S. |
| 7. Audit | Compilation globale, signatures et définitions relues ; dix dépendances transitives contrôlées par le module d'audit. |

## Sémantique des conclusions

- `FiniteHorizonBrownian` exige adaptation, continuité, départ nul,
  lois gaussiennes des incréments et indépendance vis-à-vis de toute la
  filtration passée. Les deux conducteurs sont individuellement browniens ;
  la paire n'est pas déclarée gaussienne lorsque rho est aléatoire.
- `IsContinuousLocalUnitClockItoIntegral` fournit une suite d'arrêts
  épuisants et les intégrales finies construites par complétion des sommes
  élémentaires adaptées, via `LocalBracketIntegralOnStops.integral_property`.
  Il ne désigne pas simplement un processus ayant le bon compensateur.
- Le produit WB moins l'intégrale de la corrélation originale est une
  martingale. Les densités diagonales et la covariance mixte proviennent
  de la même densité p. La factorisation mixte utilise eta>0 ; aucune borne
  inférieure uniforme n'est introduite.
- Les versions des primitives sont modifiées sur des ensembles nuls
  mesurables ; leurs égalités sont simultanées à tous les temps. Le passage
  aux arrêts ne repose pas sur des égalités presque sûres à temps fixé.
- `process_conditional_expectation` identifie le M de l'EDS comme une vraie
  espérance conditionnelle sous la loi du processus, presque partout en
  temps ; son intégrabilité est une conclusion. M est borélien et strictement
  positif partout, donc fini puisqu'à valeurs réelles.
- `WholeSpaceRootRegularity` donne les dérivées faibles brutes intégrables
  et les gradients faibles des racines dans L^r, pour tout delta>0 et
  1<r<2. Il s'agit de la même densité, sans extraction dépendant de r.
- La calibration est une égalité de lois à chaque t dans [0,T], avec la loi
  d'une diffusion scalaire réellement construite, et non seulement une
  identité de mesures d'occupation.
- L'annulation du générateur sur exp(x) produit la martingale locale par
  localisation des tests compacts ; l'espérance constante déduite de la
  cible scalaire donne la vraie martingale. Aucun Novikov n'est supposé.

## Validation exécutée

Commande : `lake build LSV LSV.OriginalCalibratedWeakExistenceAudit`.
Résultat : compilation réussie, 5569 tâches ; log
`verification/current/build.log`.

Le module [OriginalCalibratedWeakExistenceAudit.lean](LSV/OriginalCalibratedWeakExistenceAudit.lean)
contrôle les axiomes de dix énoncés, y compris les deux terminaux. Tous
retournent exactement `propext`, `Classical.choice`, `Quot.sound`. Aucun
`sorryAx`, axiome mathématique ajouté, `unsafe` ou `native_decide` n'apparaît
dans ces dépendances. Recherche des marqueurs de trous de preuve négative
dans les nouveaux modules.

## Ce que cette clôture ne prétend pas établir

Elle clôt le programme courant pour G0. Elle ne certifie pas tout le livre,
les applications Heston, E2, les variances singulières, les budgets finis du
théorème unificateur, les estimations numériques ou l'existence du modèle
à dénominateur régularisé. Elle ne prouve ni unicité ni existence forte
pour le système LSV couplé.
