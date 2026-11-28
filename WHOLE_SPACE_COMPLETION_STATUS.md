# État de la preuve complète — 28 novembre 2026

### Programme courant en sept points — clôture de la branche réelle G0

Les sept points du programme stochastique courant sont maintenant raccordés.
Le terminal est `original_calibrated_weak_existence_point`, dans
`LSV/Classical/OriginalCalibratedWeakExistence.lean`. Il part des valeurs
originales, de leurs dérivées spatiales faibles et d'un point initial ; il
construit la courbe/densité C, les flux H et la solution stochastique S.
Aucune solution, convergence, martingale ou intégrale stochastique n'est
fournie en prémisse. La variance conserve sa dépendance en (t,x,y).

- **5 fait.** `OriginalGlobalBracketDrivers.lean` construit les conducteurs
  à partir de `OriginalCovariancePathLaw`. Les primitives régulières sont
  adaptées, continues et croissantes pour les diagonales. Les densités restent
  les vrais coefficients originaux, sans borne inférieure uniforme ni moment
  inverse ajouté. `OriginalGlobalBrownianReconstruction.lean` construit W,B
  avec leur vraie corrélation et les intégrales inverses. `OriginalGlobalSDE.lean`
  vérifie l'adaptation des états, l'intégrabilité des dérives et les deux EDS
  sur un seul événement de probabilité un pour tous les temps. Le théorème
  `original_whole_space_sde` déduit cet objet des hypothèses originales.
- **6 fait.** `OriginalGlobalPriceMartingale.lean` déduit la martingale locale
  de l'annulation du générateur sur exp(x), via les vrais tests compacts
  localisés. L'ajout de la valeur initiale est justifié avec les indicatrices
  des arrêts nuls. L'espérance constante déjà démontrée donne la vraie
  martingale. `CalibratedSDEConclusions` assemble, pour le même C,H,S, les
  racines Sobolev, le M borélien strictement positif et son identification
  comme espérance conditionnelle du processus, la vraie martingale du prix,
  une diffusion scalaire effectivement construite et la calibration à chaque
  temps. La version initiale générale demande seulement le premier moment
  du prix en plus du budget gaussien du facteur ; le terminal ponctuel les
  déduit tous les deux de la masse de Dirac et n'ajoute aucune prémisse.
- **7 fait pour ce terminal.** `OriginalCalibratedWeakExistenceAudit.lean`
  contrôle les dépendances transitives de dix énoncés, y compris les deux
  terminaux. Seuls `propext`, `Classical.choice`, `Quot.sound` apparaissent.
  Les signatures et les définitions des Browniens, intégrales locales,
  régularité, occupation, trace et conditionnement ont été relues. Les
  hypothèses ont été comparées au profil H1--H5 du chapitre 4 du livre.

Validation finale : `lake build LSV LSV.OriginalCalibratedWeakExistenceAudit`
réussie (5569 tâches), log `/tmp/lsv-original-calibrated-complete-build.log`.
Le rapport [FINAL_G0_AUDIT.md](FINAL_G0_AUDIT.md) détaille les obligations.

**État du programme courant : 1 fait ; 2 fait ; 3 fait ; 4 fait ; 5 fait ;
6 fait ; 7 fait.** Cette clôture concerne le théorème fondamental réel G0
normalisé. Elle ne signifie pas que toutes les branches du théorème
unificateur, Heston, E2, les variances singulières, la régularisation du
dénominateur ou l'ensemble du livre sont intégralement formalisés.
Les checkpoints ci-dessous sont historiques et leurs anciennes frontières
ne décrivent plus le terminal courant.

### Mise à jour de l'état effectif du code

Clôture du point 4 — problème de martingale original et compensateurs (28 novembre) :

- **Fait : primitives arrêtées exactes et mesurabilité.**
  `stoppedIntegrand_primitive_prefix` intègre les vrais coefficients jusqu’à
  t∧τ. `TimeLawPrimitiveMeasurable.lean` prouve la mesurabilité jointe des
  primitives et de `driftAddedRawProduct`, sans continuité imposée sur les
  chemins exceptionnels. `ae_continuous_martingale_stopped_target` transmet
  la propriété de martingale à la cible borélienne indistinguable du vrai arrêt.
- **Fait : identification du produit brut sur le même arrêt.**
  `planar_stopped_driftAddedRawProduct_eq` raccorde les versions coordonnées,
  les coefficients originaux arrêtés et le produit brut centré. L’égalité
  utilise une seule égalité presque sûre des versions, simultanée en temps.
  Aucun processus figé après arrêt ne remplace une primitive jusqu’à l’arrêt.
- **Fait : trois compensateurs sur les localisations communes.**
  `planar_covariance_martingale_on_common_stop` déduit les vraies martingales
  M_i(t∧τ)M_j(t∧τ)−∫_0^{t∧τ}a_ij. Le produit brut provient des tests du
  générateur, puis le retrait des dérives utilise le lemme précédemment prouvé.
  Aucun carré/croisement compensé n’est supposé dans ses entrées.
- **Fait : martingales locales et compensateurs pour la loi globale LSV.**
  `exists_global_path_law_original_covariance_martingales` construit P et
  les deux versions continues coordonnées, conserve les martingales originales
  de tous les tests compacts et obtient les produits compensés sur une même
  suite d’arrêts bornants et épuisants. Il en déduit le prédicat `Locally`
  pour les deux coordonnées et tous les couples (i,j). Les budgets des dérives
  et covariances sont déduits de la même occupation, sans moment du prix initial.
- **Fait : énoncé depuis les hypothèses analytiques originales.**
  `OriginalGlobalCovarianceLaw.lean` définit `OriginalCovariancePathLaw` avec
  la loi initiale, les marginales, l’occupation, le problème de martingale
  original, les versions des coordonnées et leurs compensateurs effectifs.
  `original_whole_space_covariance_martingale_problem` construit ce résultat
  depuis les mêmes coefficients et dérivées faibles que la construction
  analytique originale. Ni C, ni ses flux, ni loi de trajectoires, martingales
  ou compensateurs ne sont fournis en entrée. Le champ de dérivées sources
  reste faible : pas de dérivée temporelle, de b, ni de rho en x.

Validation : compilation complète `lake build LSV` réussie (5560 tâches),
log `/tmp/lsv-original-covariance-global-build.log`. Les dix énoncés contrôlés
par `/tmp/LSVOriginalCovarianceGlobalAxioms.lean` ne dépendent que de `propext`,
`Classical.choice`, `Quot.sound`. Recherche négative de `sorry`, `admit`,
nouvel axiome, `unsafe` et `native_decide` dans les modules de ce bloc.

**État du programme : 1 fait ; 2 fait ; 3 fait ; 4 fait ; 5 partiel ;
6 partiel ; 7 partiel.** Le point 4 est clos pour la branche fondamentale
G0 et ses hypothèses analytiques originales actuellement formalisées.
Il ne s’agit pas encore d’un théorème final d’EDS.

**Frontière actuelle : point 5.** Construire depuis `OriginalCovariancePathLaw`
les deux `PositiveLocalBracketDriver` avec leurs densités originales strictement
positives ; choisir des versions régulières des primitives diagonales et
croisée et transmettre les martingales locales à ces versions. Raccorder
l’identité de la covariance mixte à la corrélation originale. Appliquer ensuite
`local_drivers_exists_global_brownian_reconstruction`, identifier les intégrales
inverses aux mêmes coordonnées et vérifier l’EDS originale. Les outils de
reconstruction existent ; cette instanciation globale n’est pas encore fermée.
Les points 6 (assemblage calibration/régularité/vraie martingale) et 7 (audit
final de tout l’énoncé et ses dépendances) restent ouverts.

Les checkpoints suivants sont historiques ; leurs anciennes frontières du
point 4 sont remplacées par sa clôture ci-dessus.


Versions coordonnées, arrêts communs et centrage — point 4 (28 novembre, suite) :

- **Fait : centrage sans moment initial du prix.**
  `PlanarCenteredProductMartingale.lean` remplace les multiplicateurs initiaux
  par leurs troncatures bornées. L’égalité est exacte avant sortie ; lorsque le
  point initial est hors de la boule, l’arrêt est zéro. Il obtient ainsi de
  véritables martingales de produits bruts centrés à chaque sortie spatiale,
  à partir du seul problème de martingale pour les tests compacts.
- **Fait : expression du produit brut centré.**
  `PlanarCenteredProductIdentity.lean` identifie cette compensation avec le
  produit des incréments des coordonnées moins l’intégrale des termes de
  dérive centrés et de la covariance. Seule l’intégrabilité L1 pathwise des
  coefficients est requise pour cette identité déterministe.
- **Fait : versions continues régulières de martingales locales.**
  `LocalMartingaleContinuousVersion.lean` construit une version adaptée,
  continue sur tous les chemins et nulle initialement partout, indistinguable
  du processus original. La propriété de martingale locale est conservée dans
  la relative completion ; aucun compensateur n’est fourni en entrée.
- **Fait : localisation commune bornée sans carré compensateur.**
  `ContinuousMartingalePairBoundedStops.lean` dérive les localisateurs intégrables
  du prédicat `Locally`, puis les intersecte avec les deux vrais arrêts de niveau.
  Les deux martingales arrêtées sont bornées par n+1. Monotonie et épuisement
  presque sûrs sont des conclusions, sans hypothèse de moment quadratique.
- **Fait : application à la même loi LSV globale.**
  `exists_global_path_law_original_coordinate_localizers`, dans
  `WholeSpaceOriginalCoordinateLocalizers.lean`, produit P, ses martingales de
  tests compacts, ses produits bruts centrés arrêtés, les deux versions régulières
  des coordonnées compensées originales et une même suite d’arrêts ζ_n.
  Ces arrêts sont placés avant les sorties spatiales de rayon n+1, sont
  croissants presque sûrement et finissent par atteindre T presque sûrement.
  Les deux versions arrêtées sont de vraies martingales bornées par n+1.
  Toutes les identités concernent cette même loi P et cette même densité C.
  Ni martingales coordonnées, ni versions, ni arrêts, ni compensateurs ne sont
  fournis en prémisses à ce théorème.

Validation : compilation complète `lake build LSV` réussie (5555 tâches),
log `/tmp/lsv-original-coordinate-localizers-build.log`. Les sept énoncés
contrôlés par `/tmp/LSVOriginalCoordinateLocalizersAxioms.lean` utilisent
seulement `propext`, `Classical.choice`, `Quot.sound`. Aucun trou de preuve
ou nouvel axiome dans les cinq modules de ce bloc.

**Frontière exacte :** les sous-étapes (i) versions continues et arrêts communs
et (ii) centrage sans moment initial sont désormais fournies concrètement pour
la loi LSV. Il reste à raccorder le produit brut sur les mêmes arrêts ζ_n à
`driftAddedRawProduct`, avec les véritables coefficients arrêtés, puis à
appliquer `driftCorrectedProduct_martingale` et épuiser ces arrêts. Il faut
notamment conserver l’intégration jusqu’à t∧ζ_n, plutôt que le long d’un chemin
figé après ζ_n. Les compensateurs quadratiques/croisés de la loi globale ne
sont pas encore conclus. Points 1–3 faits ; 4 partiel ; 5–7 non clos.

Ce checkpoint remplace les anciennes frontières plus bas.


Retrait des dérives dans les produits — point 4 (28 novembre, suite) :

- **Fait : produit martingale–primitive de dérive L1.**
  `MartingalePrimitiveProduct.lean` prouve qu’une martingale continue localisée
  bornée M et un champ progressif U intégrable en temps–loi donnent la martingale
  (∫U)M−∫UM. La preuve est directe par espérance conditionnelle et Fubini.
  Elle ne suppose ni intégrale stochastique de U, ni compensateur de M, ni
  intégrabilité quadratique de U. Les bornes de M peuvent être presque sûres,
  simultanées en temps. L’adaptation des primitives est également démontrée.
- **Fait : identité algébrique et compensateur après retrait des deux dérives.**
  `DriftCorrectedProductAlgebra.lean` établit la règle de produit des vraies
  primitives L1, puis identifie exactement la différence entre le produit brut
  de M+∫U, N+∫V et le produit compensé MN−∫c. Le théorème
  `driftCorrectedProduct_martingale` déduit ce dernier comme martingale lorsque
  l’identité brute du générateur est disponible sur la localisation bornée.
  L’identité brute est une prémisse explicite ; le compensateur recherché ne
  figure pas parmi les hypothèses. Ce lemme n’est pas encore son application
  à la loi LSV globale.
- **Fait : budgets L1 concrets pour la loi LSV et ses coefficients arrêtés.**
  `StoppedProgressiveL1.lean` conserve l’intégrabilité L1 d’un champ progressif
  après un arrêt quelconque. `WholeSpaceOriginalCoefficientProcesses.lean`
  déduit les budgets temps × trajectoires des quatre coefficients originaux
  à partir de l’occupation de la même loi P, puis les transmet à tout arrêt
  de la filtration relativement complétée. Aucun moment initial du prix ou
  nouveau moment quadratique des dérives n’est demandé.

Validation : compilation complète `lake build LSV` réussie (5550 tâches),
log `/tmp/lsv-drift-correction-global-build.log`. Les neuf énoncés contrôlés
par `/tmp/LSVDriftCorrectionAxioms.lean` ne dépendent que de `propext`,
`Classical.choice`, `Quot.sound`. Aucun trou de preuve ou axiome ajouté.

**Frontière exacte :** appliquer ce pont à une même localisation concrète des
coordonnées LSV. Il faut encore (i) choisir des versions continues et des arrêts
communs bornant les deux martingales coordonnées ; (ii) centrer l’identité du
produit brut à l’aide de multiplicateurs initiaux tronqués, pour ne demander
aucun moment de la loi initiale ; (iii) identifier cette identité brute avec
`driftAddedRawProduct` pour les mêmes coefficients arrêtés, appliquer le lemme
et épuiser les arrêts. Les compensateurs quadratiques/croisés globaux ne sont
pas encore conclus. Ensuite viennent la reconstruction brownienne et
l’assemblage final. Points 1–3 faits ; 4 partiel ; 5–7 non clos.

Ce checkpoint remplace les anciennes frontières plus bas ; les blocs
précédents sont conservés comme historique.


Générateur original et localisation des tests lisses — point 4 (28 novembre) :

- **Fait : budget d’approximation du générateur complet.**
  `WholeSpaceGaussianGeneratorApproximation.lean` construit un même approximant
  continu borné à partir des quatre coefficients originaux. Les multiplicateurs
  sont les dérivées du test ; la correction de chaleur εΔφ/2 est contrôlée sur
  les mêmes occupations tuées. Aucun budget du générateur entier n’est supposé.
- **Fait : martingales originales sur la même loi globale.**
  `exists_global_path_law_original_generator_martingales` instancie le passage
  borélien sur la sous-suite concrète, avec ses véritables identités arrêtées et
  ses sorties tendant vers zéro. La loi construite satisfait tous les tests
  lisses compacts avec les coefficients originaux. Les identités limites ne sont
  plus des prémisses.
- **Fait : raccordement aux hypothèses analytiques originales.**
  `original_whole_space_compact_test_martingale_problem`, dans
  `OriginalGlobalPathLaw.lean`, construit C, ses flux et P à partir des mêmes
  données que la construction analytique antérieure. Il conserve la donnée
  initiale, toutes les marginales et la mesure d’occupation de cette même loi.
- **Fait : arrêts avec continuité seulement presque sûre.**
  `LocalizedAEContinuousMartingaleStopping.lean` construit le passage à la
  filtration relativement complétée. `PlanarBorelStoppedGenerator.lean`
  l’applique aux générateurs boréliens intégrables, sans borne globale ni
  continuité imposée sur les trajectoires exceptionnelles.
- **Fait : localisation de tout test spatial lisse.**
  `PlanarCompactTestLocalization.lean` identifie les compensations arrêtées
  avec celles des coupures concrètes, puis obtient le prédicat `Locally` de
  Mathlib. La suite des sorties épuise chaque chemin. Si le point initial est
  hors de la boule, l’arrêt vaut zéro ; aucun moment initial du prix n’est ajouté.
  Le théorème original ci-dessus inclut cette conclusion locale pour tout test
  lisse, sur la même loi P.
- **Fait : algèbre des coordonnées et des produits.**
  `PlanarPolynomialGenerator.lean` prouve L(x_i)=b_i et
  L(x_i x_j)=x_i b_j+x_j b_i+a_ij, ainsi que l’égalité entre la compensation
  génératrice d’une coordonnée et sa véritable compensation par la dérive.

Validation : compilation complète `lake build LSV` réussie (5546 tâches),
log `/tmp/lsv-original-generator-global-build.log`. Les dix énoncés contrôlés
par `/tmp/LSVOriginalGeneratorGlobalAxioms.lean` ne dépendent que de `propext`,
`Classical.choice`, `Quot.sound`. Aucun `sorry`, `admit`, nouvel axiome,
`unsafe` ou `native_decide` dans les modules ajoutés/modifiés de ce bloc.

**Frontière actuelle :** le passage aux martingales originales de tests compacts
et leur localisation sont fermés. Il reste à déduire les martingales locales
M_i M_j−∫a_ij pour les coordonnées compensées M_i, en justifiant les termes de
variation finie issus de la soustraction des dérives. Les identités de
L(x_i x_j) ne sont pas encore cette identification. Ensuite : reconstruction
brownienne globale, assemblage du théorème principal et audit final.
Les points 1–3 sont faits ; 4 reste partiel ; 5–7 ne sont pas clos.

Les checkpoints du 27 novembre ci-dessous sont conservés pour l’historique ;
leurs anciennes frontières sont remplacées par celle du 28 novembre.


Passage des identités arrêtées à la limite — point 4 (27 novembre) :

- `PlanarStoppedPastTests.lean` prouve l'annulation des accroissements de
  martingales multipliés par une observation bornée du passé, puis l'applique
  au processus générateur réellement arrêté. L'observation est adaptée au
  temps s ; il n'est pas supposé qu'elle soit adaptée au temps s∧τ.
- `exists_global_path_limit_with_stopped_tests` construit une famille
  convergente concrète avec ces identités, sa domination avant sortie et ses
  sorties tendant vers zéro. Ce sont les mêmes lois que celles de la
  construction d'Euler ; aucune identité de martingale n'est fournie en entrée.
- `PlanarKilledObservationError.lean` et
  `PlanarStoppedObservationComparison.lean` contrôlent le remplacement du
  générateur dans ces identités par l'erreur L1 sur la même occupation tuée.
- `planar_continuous_observation_remove_stops` retire les véritables arrêts
  avec la probabilité de sortie. Les primitives sont intégrées jusqu'à t∧τ,
  et non le long d'un chemin gelé après τ, ce qui produirait une autre primitive.
- `planar_borel_observation_limit` assemble les identités arrêtées, ce retrait,
  la convergence étroite et la double approximation pour conclure l'identité
  limite à coefficient borélien intégrable. Il demande explicitement les
  budgets d'approximation du coefficient complet ; c'est un lemme de passage,
  pas un théorème d'existence final supposant ces budgets comme hypothèses du livre.
- `WholeSpaceGaussianKilledGeneratorEquality.lean` identifie le générateur
  localisé entier au générateur gaussien sur l'occupation avant sortie, sans
  condition supplémentaire sur le support du test. Il en déduit son
  intégrabilité à partir des flux originaux et de la domination.
  `finite_weighted_L1_error` fournit l'estimation pour combiner les erreurs
  des quatre coefficients avec les poids du générateur.

Validation de ce bloc : compilation complète `lake build LSV` réussie ;
les neuf énoncés audités par `#print axioms` ne dépendent que de `propext`,
`Classical.choice`, `Quot.sound`. Aucun trou de preuve ni axiome supplémentaire
n'a été ajouté.

**Frontière exacte du point 4 :** fournir l'approximation du générateur entier
à partir des quatre approximations déjà construites, avec ses multiplicateurs
spatiaux et le terme de chaleur εΔφ/2 ; instancier ensuite le lemme de passage
sur la sous-suite concrète. L'identification des compensateurs quadratiques
et croisés des martingales coordonnées restera à faire. Le point 4 n'est
pas déclaré fermé par le seul lemme `planar_borel_observation_limit`.

Avancement du point 4 — coefficients boréliens et observations (27 novembre) :

- **Fait : critère de martingale compatible avec les coefficients boréliens.**
  `planarPath_martingale_of_measurable_past_tests` et
  `planarPathPast_stronglyMeasurable_of_measurable` ne demandent plus la
  continuité du processus sur l'espace des chemins. Les interfaces continues
  antérieures sont conservées comme conséquences de ce critère mesurable.
  `PlanarBorelGeneratorMartingale.lean` déduit mesurabilité, intégrabilité et
  continuité temporelle presque sûre depuis le budget d'occupation.
- **Fait : contrôle L1 des observations pondérées.**
  `PlanarPathCoefficientL1Budget.lean` contrôle les primitives à chaque temps
  et leur différence multipliée par n'importe quel test continu borné des
  chemins. L'erreur est au plus la norme du test fois l'erreur sur l'occupation.
- **Fait : approximation continue uniforme et disparition de sa moyenne gaussienne.**
  `WholeSpaceGaussianContinuousCoefficientApproximation.lean` choisit un
  approximant continu compact avant les paramètres de lissage et de sortie.
  `SpatialGaussianContinuousError.lean` prouve la disparition du commutateur
  gaussien par un couplage avec le même gaussien standard et convergence dominée.
  `WholeSpaceGaussianContinuousCoefficientLimit.lean` l'intègre sur le temps.
  Son énoncé `occupation_exists_continuous_diagonal_approximation` compare les
  coefficients moyennés au même coefficient continu fixe sur toute famille
  dominée assez fine, sans borne inférieure de densité ni moment du prix initial.
- **Fait : conservation des martingales de tests de la famille choisie.**
  La construction de la famille et la sélection diagonale conservent désormais
  tous les tests lisses compacts comme conclusions dérivées de leur même
  sous-suite d'Euler. `localizedGaussianEuler_diagonal_path_limit` conserve ces
  martingales avec les lois approximantes, leur domination et leur convergence
  vers la loi globale. La preuve ne les déduit pas de la seule EDS en prémisse.
- **Fait : passage étroit des observations à coefficient continu fixe.**
  `PlanarContinuousCoefficientObservation.lean` utilise la continuité bornée
  jointe, sans imposer de constante de Lipschitz. Le champ original est défini
  dans `OriginalPathCoefficientField.lean` et son générateur est identifié avec
  le générateur non linéaire original de la même densité.

La compilation complète `lake build LSV` a réussi après ces modifications.
Les huit énoncés principaux contrôlés par `#print axioms` ne dépendent que
de `propext`, `Classical.choice` et `Quot.sound`. Aucun `sorry`, `admit`,
nouvel axiome, `unsafe` ou `native_decide` n'a été ajouté dans ces modules.

**Le point 4 demeure partiel.** Le passage et le retrait des arrêts sont
désormais assemblés dans le lemme mentionné en tête de ce fichier ; il reste
à fournir son budget pour le générateur complet de la famille concrète.
`original_generator_martingale_of_past_tests` conserve explicitement ces
identités en prémisse : cet énoncé n'est pas la clôture du point 4.
Il restera ensuite les martingales coordonnées localisées et leurs compensateurs
quadratiques/croisés, avant la reconstruction brownienne globale.

Clôture des points 1–3 du programme probabiliste (27 novembre) :

1. **Fait : dérives arrêtées et lois initiales.**
   `GaussianInitialPathTightness.lean` établit la tension des lois initiales
   lissées et de leurs chemins constants, sans aucun moment supplémentaire.
   `BoundedStoppedDriftTightness.lean` construit les primitives arrêtées
   mesurables et traite la famille bornée. `StoppedDriftResidual.lean`
   démontre la linéarité simultanée en temps et le contrôle de la distance
   uniforme depuis l'occupation, pour des coefficients seulement intégrables.
   `localizedGaussian_exists_tight_stopped_drifts` applique ces résultats aux
   véritables champs localisés, avec un seuil choisi avant l'indice de la
   famille. Les bornes individuelles peuvent diverger avec cet indice.
2. **Fait : tension des trajectoires complètes.**
   `localizedGaussian_exit_stopped_paths_isTight` assemble les conditions
   initiales, les dérives et les intégrales stochastiques des mêmes EDS,
   dans les deux coordonnées, sans supposer leur indépendance.
   `TightnessVanishingExit.lean` retire les véritables premiers temps de
   sortie à erreur tendant vers zéro ; la preuve conserve le préfixe fini.
3. **Fait : loi globale et raccordement aux hypothèses analytiques originales.**
   `localizedGaussianEuler_diagonal_path_limit` construit une sous-suite
   et une probabilité sur les chemins continus, identifie toutes ses
   marginales, sa loi initiale et sa densité d'occupation avec celles de la
   même courbe C. Il conserve les lois approximantes, leurs EDS et leurs
   dominations avant sortie pour le passage au problème de martingale.
   `exists_global_path_law` choisit concrètement ε_m=1/(m+1) ; aucune suite
   de lissage, convergence ou loi limite n'est fournie en prémisse.
   `OriginalGlobalPathLaw.lean`, théorème
   `original_whole_space_global_path_law`, construit d'abord C et H depuis
   les mêmes hypothèses que `original_whole_space_generator_fluxes`, puis
   applique cette extraction. Ni C ni H ni une loi de trajectoires ne sont
   fournis en entrée à cet énoncé.

Ces résultats ont été compilés. Le contrôle des axiomes de leurs énoncés
principaux ne donne que `propext`, `Classical.choice`, `Quot.sound`.
Le raccordement aux hypothèses originales est effectué pour la réalisation
continue des marginales. Ce n'est pas encore un théorème final d'EDS : les
identités de martingale originales ne sont pas conclues par ces énoncés.

**Frontière actuelle : point 4.** La loi globale obtenue n'est pas encore
identifiée comme solution du problème de martingale original. Il reste à
passer aux identités pour les coefficients boréliens non bornés et aux
compensateurs quadratiques/croisés, puis à effectuer les points 5–7
(reconstruction brownienne globale, théorème principal et audit final).
La seule identification des marginales ne remplace pas cette étape.
`PlanarPathOccupationL1.lean` identifie l'occupation à l'image de la mesure
temps × trajectoires, en déduit Fubini pour les coefficients boréliens
intégrables et la continuité presque sûre de leurs primitives.
`global_path_generator_coefficients_integrable` l'applique aux quatre
coefficients originaux de la même loi globale, sans ajouter de borne ni
d'intégrabilité en prémisse. C'est un raccordement préparatoire du point 4,
pas encore le passage aux identités de martingale.

Les paragraphes suivants sont historiques ; les frontières qu'ils
mentionnent sont remplacées par l'état ci-dessus lorsqu'elles ont été fermées.

Transfert de tension (27 novembre) :
`TightnessUniformApproximation.lean` démontre le transfert par petite
distance uniforme en probabilité dans un espace métrique complet. La
preuve construit un compact par intersection de voisinages fermés de
compacts approximants à rayons tendant vers zéro ; elle ne suppose pas
compacts les voisinages individuels dans l'espace des chemins.
`Classical/WholeSpaceGaussianStoppedMartingaleTightness.lean` l'applique
aux intégrales originales arrêtées des EDS localisées dominées. Le
théorème `localizedGaussian_exists_tight_stopped_integrals` extrait la
famille mesurable depuis les EDS, conserve l'identité des coordonnées,
et démontre la tension de ses lois arrêtées. L'intégrale originale est
fixée avant les seuils de troncature ; les choix ultérieurs sont identifiés
par l'identité de coordonnée, ce qui évite une extraction incohérente.
Les modules ont été vérifiés par Lean.

La frontière n'est donc plus la tension de la composante martingale
arrêtée. Restent la tension de la dérive arrêtée, celle des conditions
initiales, l'assemblage en trajectoires planes arrêtées, puis la suppression
des sorties sur la famille diagonale. L'extraction de la loi globale et
son problème de martingale original restent ouverts.

Quatrièmes moments et tension de la partie tronquée :
`continuous_bounded_speed_clock_fourth_bound` traite la vitesse générale
L², et `BoundedStoppedEnergyClock.lean` construit les horloges d'énergie
continues avec leur vitesse déterministe. Le théorème
`clipped_diffusion_fourth_bound` fournit aux pièces réelles tronquées la
borne 8(K+1)²(t-s)² pour ε≤1.
`ScalarFiniteHorizonTightness.lean` transfère le critère déjà démontré sur
l'intervalle unité à [0,T], sans moment initial supplémentaire.
`ClippedIntegralPathTightness.lean` en déduit la tension des lois des
pièces tronquées à seuil fixé, avec loi initiale nulle démontrée depuis
leurs certificats. Les modules ont été vérifiés par Lean.

Frontière suivante : transférer la tension par approximation uniforme en
probabilité (le critère d'égalité hors d'un mauvais événement ne suffit
pas pour une petite distance non nulle), puis ajouter la dérive et la loi
initiale. La tension des trajectoires complètes LSV demeure ouverte.

Contrôle uniforme du résidu :
`Classical/WholeSpaceGaussianUniformStochasticResidual.lean` démontre
`localizedGaussian_uniform_stochastic_residual`. Pour tout seuil a>0 et
toute probabilité δ>0, un même K est choisi avant ε, n, la loi localisée
dominée et la coordonnée i. La pièce tronquée est construite et la
probabilité que sa distance uniforme à l'intégrale originale arrêtée
dépasse a est <δ. Les identités de coordonnée et le certificat de la pièce
sont conservés. Le contrôle du résidu demandé au point 2 est donc obtenu
pour les lois localisées dominées de la famille ; aucune pièce n'est une
prémisse de cet énoncé.

Début du point 3 : `ContinuousMartingaleLipschitzClockFourth.lean` prouve
la borne de quatrième moment 8(t-s)^2 pour un compensateur à vitesse au
plus un, sans supposer la martingale bornée. La preuve construit les
arrêts de niveau et les retire par Fatou. Ce lemme technique utilise une
version initialement nulle partout ; la variante
`continuous_lipschitz_clock_fourth_bound_ae_zero` traite également la
version nulle presque sûrement par la réparation adaptée déjà construite.
Il reste la vitesse générale, puis l'application aux
pièces tronquées construites. Le contrôle complet des oscillations et la
tension demeurent ouverts.

Assemblage concret du résidu (27 novembre) :
`PlanarOriginalStoppedPiece.lean` construit la pièce à coefficient brut et
son égalité simultanée avec l'intégrale originale arrêtée, puis construit
la pièce tronquée contre le même Brownien. La borne maximale concerne
directement la distance à l'intégrale originale arrêtée.
`Classical/WholeSpaceGaussianConstructedResidual.lean`, théorème
`localizedGaussian_constructed_residual`, applique l'ensemble aux deux
coordonnées des EDS gaussiennes localisées. Ses entrées sont la loi de
l'EDS localisée et sa domination avant sortie (déjà fournies par la
famille construite), les budgets originaux et le seuil. Aucune pièce
d'intégrale, égalité de résidu ou convergence de résidu n'est supposée.
Il conserve l'égalité de la coordonnée avec sa dérive et son intégrale
originale, et contrôle la distance uniforme au carré par quatre fois
le budget original de troncature. Le module a été vérifié par Lean.
Restent la sélection d'un seuil commun aux deux coordonnées et la forme
uniforme en probabilité, puis les oscillations de la partie tronquée.

Égalité des coefficients sur l'occupation (27 novembre) :
`PlanarKilledOccupationSupport.lean` démontre le support spatial strict
de l'occupation avant sortie.
`Classical/WholeSpaceGaussianKilledCoefficientEquality.lean` en déduit
l'égalité presque partout des covariances localisées et moyennées sur
cette même occupation, et non seulement l'égalité de leurs primitives.
`localizedGaussian_diffusion_residual_occupation` contrôle directement
les racines et troncatures des coefficients diagonaux réellement utilisés
dans l'EDS localisée, avec la correction ε, par le budget original.
Ces énoncés ont été vérifiés par Lean. Le transfert des certificats des
intégrandes réparés (clip par la borne de l'approximation fixée) vers les
coefficients bruts demande encore une congruence sur les sections
temporelles exceptionnelles avant l'assemblage stochastique final.

Le transfert complet d'une pièce sur un ensemble de temps négligeable est
maintenant démontré dans `LocalizedPieceIntegrandCongruence.lean` : il
préserve aussi le compensateur quadratique, et pas seulement le certificat
d'intégrale. Ce module a été vérifié par Lean. L'application de cette
congruence aux pièces choisies et leur assemblage avec le budget ci-dessus
restent à effectuer.

Identification de l'énergie :
`bracketEnergyMeasure_square_integral_of_memLp` étend l'identité de la
mesure d'énergie aux intégrandes de seule énergie finie.
`PlanarStoppedEnergyOccupation.lean` identifie cette énergie à l'intégrale
avant sortie puis à l'intégrale contre l'occupation tuée de la même loi.
`planar_integral_pieces_residual_occupation` en déduit le contrôle maximal
des deux vraies pièces, sans hypothèse supplémentaire de budget d'énergie.
`Classical/WholeSpaceGaussianStochasticResidual.lean` raccorde ce contrôle
aux racines des coefficients moyennés et tronqués : le membre droit est
quatre fois le budget de troncature de l'occupation originale. Les
certificats des deux pièces sont encore fournis en entrée à ce dernier
énoncé ; il reste à l'instancier avec les pièces de la famille concrète,
en justifiant l'égalité des coefficients localisés et moyennés avant
sortie. Le contrôle uniforme complet de cette famille reste ouvert.

Complément sur les approximations arrêtées :
`unitClock_exists_stopped_piece` construit la pièce tronquée directement
sur le même conducteur arrêté ; la preuve commune a été extraite de
`stopped_bounded` pour éviter sa duplication.
`LocalizedBracketResidualMaximal.lean` démontre la borne maximale L2 de la
différence des pièces à partir de leur véritable isométrie de différence.
`LocalizedStoppedIntegralApproximation.lean` construit la pièce approchée
et transfère cette borne à la distance uniforme de l'intégrale locale
originale arrêtée, par l'égalité simultanée avec sa pièce finie. Ces
résultats compilent. Le membre droit est encore exprimé dans la mesure
d'énergie du conducteur arrêté ; son identification avec le budget
uniforme de l'occupation LSV reste à raccorder avant de déclarer le
contrôle probabiliste uniforme fermé.

Raccordement des intégrales arrêtées (27 novembre) :
`LocalizedUnitClockIntegralUniqueness.lean` démontre l'unicité globale des
certificats locaux malgré des suites de localisation différentes, puis
`eq_stopped_piece` identifie une pièce finie construite à un arrêt arbitraire
avec la version arrêtée de l'intégrale locale existante. `stopped_bounded`
construit cette pièce depuis les deux identités de martingale du conducteur
et la progressivité bornée, sans hypothèse d'identification.
`PlanarStoppedDiffusionIntegral.lean` applique ce résultat aux deux
coordonnées d'une véritable `HasPlanarBrownianPathSDE`, avec borne de
covariance seulement presque partout en temps, et conserve l'égalité EDS
simultanée à tous les temps arrêtés sur la même loi. Les modules compilent.
La borne utilisée peut dépendre de l'approximation fixée. Restent le
raccordement des intégrales tronquées au même conducteur arrêté, la borne
maximale de leur différence à partir de l'énergie uniforme déjà démontrée,
puis les oscillations de la partie tronquée. Le point 1 complet n'est donc
pas encore déclaré fermé.

`PlanarTruncatedDiffusionIntegral.lean` construit effectivement une version
continue mesurable de l'intégrale de `sqrt(clip K f + c)` contre le même
conducteur canonique, à partir des identités de martingale de ce conducteur
et de sa continuité. La progressivité du champ borélien est démontrée sur
la filtration naturelle augmentée ; aucune intégrale tronquée n'est donnée
en prémisse. Le module compile. Il reste à arrêter ces intégrales et à
identifier leur différence avec le résidu de l'intégrale locale fournie
par l'EDS, puis à contrôler les oscillations de la partie bornée.

Le module `Classical/WholeSpaceGaussianDiffusionResidual.lean` établit
l'énergie du véritable résidu racine carrée après troncature, y compris
une correction additive de covariance (donc la chaleur ε).
`timeGaussianKilledOccupation_uniform_diffusion_residual` choisit un seuil
avant ε, le rayon et la loi dominée ; la borne tend vers zéro par le budget
de l'occupation originale. `timeGaussianKilledPath_diffusion_residual_energy`
transfère ce budget aux primitives sur les trajectoires arrêtées avec leur
intégrabilité. La construction des intégrales stochastiques tronquées et
leur identification aux certificats locaux LSV restent nécessaires pour
fermer le contrôle des oscillations.

Avancement du contrôle des oscillations :
`continuous_martingale_maximal_probability` dans `DoobL2Continuous.lean`
déduit de Doob L2 la borne
`ε² * μ.real {ω | ε ≤ ‖X ω‖} ≤ 4 * ∫ (X ω tend)² dμ`.
Le module a été vérifié par Lean. Cette borne permet de contrôler un résidu
martingale par son énergie terminale ; la décomposition concrète uniforme
de la famille LSV en partie tronquée et résidu reste ouverte. Elle ne doit
pas être remplacée par une hypothèse de quatrième moment uniforme.

Correction du 27 novembre : le lemme historique
`tight_of_stopped_tight_and_bad_event` utilise `planarStoppedPath` au temps
terminal, donc l'identité sur les chemins. Sa compilation ne ferme pas le
raccordement par arrêt au premier temps de sortie. Le nouveau critère
`tight_of_tight_approximations` autorise de vrais opérateurs d'arrêt dépendant
de la précision, et une erreur de probabilité tendant vers zéro. Son
instanciation avec les lois LSV et le contrôle de leurs oscillations restent
à démontrer. La description historique du raccordement ci-dessous doit être
lue avec cette correction.

Le fichier `LSV/Classical/WholeSpaceGaussianApproximationFamily.lean` contient
maintenant le théorème `localizedGaussianEuler_family`, qui instancie
`localizedGaussianEuler_family_of_defects` avec le lemme concret
`localizedGaussianEuler_defects_tendsto_of_near_error`. La famille réelle
construite ne reçoit donc plus la convergence des défauts positifs comme
hypothèse externe. La comparaison des lois tuées, l'exhaustion des masses et
la convergence des marginales bornées sont ainsi fermées pour chaque
ε>0 dans la branche G0. Les paragraphes historiques ci-dessous qui
décrivent encore cette convergence comme une prémisse doivent être lus comme
des checkpoints antérieurs et ne constituent plus l'état courant.

La frontière actuelle se situe après cette famille : il reste à obtenir une
tension uniforme des lois de trajectoires lorsque ε et la localisation
varient, puis à identifier une loi globale et ses identités de martingale.

Un raccordement abstrait de cette tension est maintenant formalisé dans
`LSV/PlanarTightnessFromStopped.lean`. Le théorème
`tight_of_stopped_tight_and_bad_event` montre qu'une famille de lois sur les
chemins est tendue dès que les lois des chemins arrêtés à un rayon fixé sont
tendues et que l'événement de sortie a une probabilité uniformément petite.
La preuve ne suppose aucune égalité de marginales et ne masque pas le terme
de sortie : elle utilise l'inclusion explicite entre le complément d'un
compact, l'événement de sortie et l'image inverse du complément par le chemin
arrêté. Le raccordement restant à faire est son instanciation avec les
bornes de quatrième moment locales de la famille LSV.

Le théorème d'existence faible sur l'espace entier **n'est pas encore
formalisé de bout en bout**. Ce document distingue les résultats effectivement
démontrés des données auxiliaires qui doivent encore être construites.
Il ne donne pas de pourcentage : compter des lignes ou des lemmes ne mesure
pas la difficulté des étapes restantes.

Rappel du bloc scalaire (4 novembre 2026) : les **neuf étapes du sous-programme
scalaire sont fermées**, y compris la densité borélienne strictement positive,
les bornes gaussiennes globales et l'assemblage depuis H1. Le même P et le même
Brownien portent l'EDS originale, la bonne trace, FP et la cible de toute la
famille q_n. Les points globaux 2 et 4 sont ainsi fermés pour la branche réelle
G0. Cela ne ferme pas la construction jointe sur l'espace entier.

Validation du bloc gaussien et de son assemblage : **71 modules,
392 déclarations publiques, 7 459 lignes**. Compilation complète réussie
(4 886 tâches), 3 989 contrôles de signatures et 4 333 contrôles d'axiomes.
Les 941 sources locales ont été contrôlées sans `sorry`, `admit`, `axiom`,
`unsafe` ou `native_decide` hors commentaires et chaînes. Seuls `propext`,
`Classical.choice` et `Quot.sound` apparaissent dans les dépendances.
Rapport conservé : [SCALAR_NINE_STAGE_AUDIT.json](docs/history/SCALAR_NINE_STAGE_AUDIT.json).

## Comparaison avant la sortie et sélection diagonale

Le développement de Taylor intégré du noyau d’Euler est identifié avec le
polynôme des six moments. La somme des vrais résidus spatiaux est donc
bornée par une constante fois `sqrt(h) + h`. La convergence temporelle
déjà démontrée complète la convergence des défauts du noyau. Le théorème
`localizedGaussianEuler_killed_comparison` en déduit la domination des
lois avant la sortie, à régularisation et localisation fixées.

`original_localized_diagonal_approximations` construit, à partir des
données originales de la branche G0, une même courbe Fokker–Planck et une
suite de vraies diffusions localisées. Pour chaque valeur positive de la
régularisation dans une suite tendant vers zéro, la localisation est
choisie pour que la probabilité de sortie avant ou à T soit au plus
cette valeur. Les marginales de ces diffusions convergent étroitement
vers celles de la courbe originale à tout temps.

La contraction L1 du moyennage gaussien est maintenant établie entre
l’occupation originale et l’occupation régularisée. L’erreur de
troncature des coefficients moyennés, intégrée avant la sortie, est
majorée par l’erreur de troncature d’un seul coefficient dans
l’occupation originale. Ce majorant tend vers zéro, uniformément en
epsilon et en localisation. Fubini identifie cet estimateur à un
véritable coût le long des trajectoires, même pour des coefficients
boréliens non bornés.

`timeGaussianKilledGenerator_uniform_time_modulus` contrôle simultanément
tous les incréments temporels de chaque caractéristique arrêtée hors d’un
événement borélien de probabilité arbitrairement petite. La borne est
`(K+1)*(t-s)+r`, avec K choisi avant epsilon dans (0,1] et le rayon de
sortie. L’unité supplémentaire contrôle la covariance de chaleur.
`localizedGaussianField_stopped_characteristics` identifie les mêmes
primitives de dérive et de covariance pour les coefficients effectivement
utilisés par les EDS localisées.

Le passage à une loi sur les trajectoires demande encore de transférer
le contrôle des caractéristiques arrêtées aux oscillations des
martingales, puis d’extraire une loi limite. L’identification du générateur
et la reconstruction brownienne pour la loi finale suivent ce passage.
L’assemblage des branches du théorème unificateur reste ouvert.

## Adjoint d’Euler — moments sur une cellule et reste intégré

Les six moments bruts du profil normalisé réel sont identifiés. Le
polynôme formé à partir de leurs dérivées donne la densité gelée plus
l’adjoint des coefficients moyens multiplié par le pas, avec la correction
exacte d’ordre deux due au produit extérieur de la dérive moyenne. Cette
correction dispose d’une borne L1 uniforme sur la boule.

L’adjoint de la cellule est raccordé à l’intégrale temporelle de la
source borélienne gelée. Le reste de Taylor intégré du profil réel est
borné dans L1 par une constante fois h sqrt(h), pour la régularisation
et la coupure fixées. Le lemme de sommation transforme les bornes locales
en h sqrt(h) et h² en une borne globale en sqrt(h) et h.

La dérivation sous l’intégrale est vérifiée aux ordres un et deux pour chacun
des six moments du même profil, avec un majorant gaussien intégrable.
Le rapprochement avec le polynôme de Taylor intégré et la sommation du
résidu réel sont établis par le raccordement ci-dessus.

## Moyennes C3 et enveloppe du profil réel

Le transfert C3 aux moyennes de cellule et l'enveloppe uniforme intégrable
du profil réel sont désormais démontrés. Les points 14 et 15 du programme
global restent ouverts ; le présent lot ne suppose pas leur conclusion.

- `localizedGaussianEuler_averaged_uniform_C3` et
  `localizedGaussianEuler_averaged_iteratedFDeriv_uniform` donnent les
  véritables dérivées spatiales jusqu'à l'ordre trois des moyennes de
  dérive et de covariance. Les dérivées des sections temporelles sont
  mesurables par limites de quotients différentiels. Le passage de ces
  dérivées sous l'intégrale utilise les budgets communs, sans continuité
  ni dérivée des coefficients en temps.
- `normalizedEulerGaussianParameter_profile_budget` contrôle ensemble les
  cinq paramètres du même noyau réel : sqrt(h) fois les deux moyennes de
  dérive, et les trois coefficients de Cholesky de la covariance moyenne.
  Les constantes précèdent t, h et x ; 0<h<=T et les deux minorants
  sqrt(epsilon) sont démontrés explicitement.
- `normalizedEulerGaussianSource_uniform_derivative_envelope` fournit,
  pour la source réelle chi_n*rho_epsilon(t) et k<=3, le majorant
  B*(1+norm(z))^6*exp(-gamma*norm(z)^2), gamma>0, uniforme sur tout le
  support spatial et en chaque cellule. Les inverses des pivots sont
  dérivés sur leur intervalle compact positif, et non fournis en prémisse.
  L'intégrabilité est prouvée pour la norme produit effective du plan.
- La même enveloppe reste intégrable avec le poids norm(z)^3 du Taylor
  fort. Les dérivées restent dans le support compact fixe de la source,
  ce qui donne un majorant de leurs normes L1 spatiales.
- `normalizedEulerGaussianSource_joint_C3` et les lemmes génériques de
  continuité partielle justifient la mesurabilité conjointe réelle des
  dérivées. `normalizedEulerGaussianSource_uniform_integrated_derivatives`
  et `_uniform_product_derivatives` établissent ensuite un même budget
  fini pour les intégrales pondérées en z et x. L'intégrabilité nécessaire
  à Fubini est donc démontrée pour ces champs, pas présumée à partir d'une
  intégrale totalisée.

Les hypothèses originales G0 restent celles de la construction : v peut
dépendre de (t,x,y), aucune dérivée rho_x ni b_y dans la branche ordinaire,
aucun nouveau moment initial du prix. Les constantes peuvent dépendre de
epsilon et de la localisation fixés. Ce lot ne traite pas les autres
branches du théorème unificateur.

Validation de ce lot : **21 modules, 80 déclarations publiques, 2 022 lignes**.
Compilation complète réussie (5 479 tâches), 6 305 contrôles de signatures
et 6 649 contrôles d'axiomes. Les 1 536 sources locales ne contiennent aucun
`sorry`, `admit`, `axiom`, `unsafe` ou `native_decide` hors commentaires et
chaînes. Seuls les trois axiomes standards apparaissent. Rapport :
[GAUSSIAN_PROFILE_ENVELOPE_AUDIT.json](docs/history/GAUSSIAN_PROFILE_ENVELOPE_AUDIT.json).

## Raccordement précédent — noyau adjoint réel et Taylor fort

Les points 1–13 restent fermés pour la branche réelle G0. Le point 14
reste ouvert : le présent lot ferme des préparatifs concrets de la
comparaison, sans supposer leur conclusion.

- Les vrais coefficients gaussiens ont maintenant des bornes C3 uniformes
  sur chaque compact. La coupure existante donne un budget C3 global et
  des Hessiennes globalement lipschitziennes pour le même champ localisé,
  sur un ensemble commun de temps de mesure pleine. Les constantes
  dépendent de epsilon et de la localisation fixés, sans nouveau moment
  du prix ni nouvelle dérivée des coefficients originaux.
- Le changement de variables x=y−sqrt(h)z identifie exactement la densité
  adjointe du noyau d'Euler existant. Le jacobien en dimension deux est
  traité et la covariance est intégrée AVANT sa factorisation. Les
  paramètres normalisés sont les véritables moyennes de cellule ; leurs
  bornes et leur ellipticité sont uniformes en pas, cellule et position.
  Pour les moyennes gaussiennes sqrt(h)*b_moyen, la restriction h<=T est
  explicite et donne le budget sqrt(T)*K.
- La source réellement transportée est chi_n*rho_epsilon(t). Elle est C3,
  de support compact et ses dérivées jusqu'à l'ordre trois sont L1.
  Sa mesure, son adjoint borélien et sa densité transportée sont identifiés
  aux objets déjà construits, y compris au bord du support de la coupure.
- `localizedGaussianEuler_near_error_sum_le_spatial_freeze` réduit la
  vraie somme d'erreurs intérieures à la somme du résidu spatial et à
  l'erreur de gel temporel. La disparition de cette dernière est déduite
  des mêmes données originales ; elle n'est pas une prémisse.
- Les six moments du noyau triangulaire, avec leur intégrabilité, sont
  démontrés depuis les innovations gaussiennes. La formule de Taylor
  spatiale intégrale et une vraie estimation L1 du reste sont vérifiées.
  Pour chaque z fixé, le reste est majoré par
  |r|^3*norm(z)^3/2 fois l'intégrale spatiale de la norme de D3 du profil.
  Dans le corollaire gaussien, cette intégrabilité spatiale est déduite
  de C3 et du support compact, sans être supposée.

**Frontière exacte après le nouveau lot.** Le passage C3 aux paramètres
moyennés et l'enveloppe intégrable sont fermés. Il reste à justifier les
dérivations des moments sous cette intégrale et à assembler l'identification
des coefficients du développement adjoint. Ces éléments doivent démontrer
`localizedGaussianEulerSpatialResidualSum -> 0`. Le terminal actuel
`localizedGaussianEuler_near_error_tendsto_of_spatial_residual` garde
explicitement cette convergence spatiale en prémisse. Aucune comparaison
inconditionnelle ni EDS LSV originale n'est déclarée fermée.

Les identités d'intégrales totalisées de changement de variables ne
remplacent pas l'intégrabilité : celle du transport réel vient des
théorèmes de densité et de la source finie déjà vérifiés.

Validation du lot : **18 modules, 102 déclarations publiques, 2046 lignes**.
Compilation complète : 5458 tâches ; 6225 signatures et
6569 contrôles d’axiomes, tous réussis. Les 1515 sources
locales ont été contrôlées sans preuve admise ni axiome ajouté ; seules
les dépendances standard propext, Classical.choice et Quot.sound apparaissent.
Rapport central : [ADJOINT_EULER_PREPARATION_AUDIT.json](docs/history/ADJOINT_EULER_PREPARATION_AUDIT.json).

## Checkpoint précédent — lois avant sortie et identité de Dynkin

`original_localized_killed_approximations` part des mêmes données originales
G0 et construit, pour chaque régularisation et localisation, la vraie loi P,
son EDS et l'identité de Dynkin des coupures de sortie. La loi tuée est la
marginale restreinte aux chemins encore dans la boule ; son occupation est
une mesure construite par restriction du produit temps-trajectoires et
image mesurable. L'identité vient de l'arrêt optionnel de la martingale du
générateur, avec intégrabilité et Fubini démontrés.

La survie à T est traitée séparément du temps d'arrêt plafonné à T. Les
départs hors du domaine et les sorties exactement à T sont inclus. Aucun
moment initial du prix n'est ajouté. L'indice de localisation 4n+3 laisse
une zone tampon : les coefficients sont inchangés jusqu'à 4(n+1), tandis
que la sortie et le support du test sont dans la boule de rayon 2(n+1).

La récursion discrète tuée est maintenant identifiée à la véritable chaîne
gaussienne, par la formule de tour conditionnelle. La survie polygonale
équivaut à celle de tous les sommets. Le passage de Portmanteau traite des
temps de grille variables et la même loi limite, sans supposer que la
frontière de l'événement de survie a une probabilité nulle. **Ce passage
reste conditionné à la convergence des vrais défauts positifs.**

`timeGaussianLaw_occupation` identifie l'occupation de la courbe de référence
à sa densité gaussienne ; ses cinq coefficients de générateur sont L1.
La domination des marginales tuées entraîne celle de leur occupation.
Avec la Dynkin déjà construite, `timeGaussianKilled_exhaustion` en déduit
l'épuisement des masses et la convergence des tests. Le transfert vers
les vraies marginales localisées et vers les probabilités de sortie est
démontré pour des lois P_n différentes, sans couplage commun.

Le même P peut maintenant être conservé avec sa véritable sous-suite
d'Euler. `localizedGaussianEuler_family_of_defects` assemble ainsi la
bonne loi initiale, l'EDS, la comparaison, les probabilités de sortie et
les limites des marginales pour une seule famille. Son entrée `hdef`
est explicitement la convergence des sommes de défauts positifs ; elle
n'est ni démontrée par ce raccordement, ni une hypothèse du livre.

La référence gaussienne dispose de six vrais jets spatiaux intégrables.
Les intégrations par parties identifient une source adjointe réelle,
intégrable sur l'espace-temps. `timeGaussianDensity_strong_increment`
démontre la primitive temporelle forte sur chaque [s,t], y compris depuis
zéro, ainsi que sa borne L1. La continuité forte W2,1, sa borne uniforme
et son module uniforme sont également obtenus depuis la même courbe C,
sans moment initial du prix ni continuité temporelle des coefficients.

La densité triangulaire des vrais noyaux d'Euler est identifiée par Tonelli
et deux transports affines gaussiens. Les pivots non nuls sont déduits de
l'ellipticité intégrée ; leur positivité n'est pas supposée séparément.
Le mélange de ces noyaux produit réellement la densité adjointe L1.
La décomposition du défaut positif sépare le résidu intérieur en L1
d'une entrée extérieure, dont la somme tend vers zéro grâce au tampon.
Le développement adjoint intérieur avec reste o(h) reste à démontrer.
Une simple estimation de Taylor contre des tests lisses ne le remplace pas.

Les six multiplicateurs de l'adjoint disposent maintenant de versions
boréliennes explicites, construites depuis les jets du numérateur et du
dénominateur gaussiens. Leur identification aux vraies dérivées, leur
budget sur chaque compact et l'identité avec la source temporelle sont
démontrés. `timeGaussianRestrictedAdjoint_freeze_tendsto` applique ainsi
le gel temporel aux coefficients adjoints réels ; aucune mesurabilité en
norme d'opérateur ni intégrabilité supplémentaire des produits n'est
supposée. Les coefficients régularisés sont C3 en espace ; seules leurs
bornes jusqu'à l'ordre deux sont actuellement uniformément établies.

`localizedGaussianEuler_exists_all_killed_dynkin_subsequence` conserve
tous les tests de Dynkin admissibles avec le même P et la même sous-suite.
Cette propriété prépare les estimations de sortie à rayon fixé nécessaires
à la tension des lois localisées. L'épuisement au rayon propre de P_n et
la seule convergence de leurs marginales ne prouvent pas cette tension.

**Toujours ouvert :** établir la convergence des défauts positifs pour
la vraie référence gaussienne, puis construire la loi de trajectoires sans
coupure et retirer la régularisation. Les implications d'épuisement ne
fournissent pas la domination manquante. Les points 14 et 15 restent ouverts.

## Checkpoint précédent — trajectoires localisées et EDS construites

La chaîne d'Euler est maintenant réellement paramétrée par les coefficients
localisés de la même courbe C : dérive et covariance sont intégrées sur chaque
cellule temporelle avant factorisation. Aucune continuité en temps ni moment
initial du prix n'est demandé. Les moments des déplacements, la tension des
interpolations continues et une sous-suite commune sont démontrés.

`original_localized_sde_approximations` part des données originales G0,
construit une même C avec Fokker–Planck et sa régularité Sobolev, puis pour
chaque epsilon>0 et chaque localisation m produit une vraie loi P de chemins
continus. Sa loi initiale est exactement la loi originale convoluée. Les deux
coordonnées compensées, leurs carrés et le produit croisé compensés sont de
vraies martingales pour cette même P. Les deux browniens et les intégrales
stochastiques sont construits sur ce même espace, et l'EDS utilise les vraies
entrées du champ localisé, sans garder les réparations sur les temps nuls.
L'identité stochastique vaut simultanément à tous les temps sur un événement
plein. Ni martingale ni solution n'est une prémisse de ce terminal.

**Frontière essentielle :** il s'agit encore des coefficients régularisés et
localisés. Les marginales positives de P ne sont pas identifiées à la courbe
régularisée sans coupure. La comparaison des lois tuées, la non-explosion,
le retrait des coupures et de la régularisation restent des démonstrations
à fermer. Les points 14 et 15 restent ouverts.

Le générateur réel est maintenant codé avec ses cinq dérivées spatiales.
Le rayon 2n+1, et non n, garantit son égalité avec le générateur sans coupure
sur tout le support du test de sortie d'indice n. Les marginales d'une loi de
chemins sont étroitement continues ; la formule de Fubini et le passage d'une
vraie martingale de générateur à leur équation faible sont démontrés sans
moment ni densité supplémentaire.

`original_localized_weak_solutions` ferme aussi le problème de martingale
pour tous les tests lisses compacts et la même P. Le défaut d’Euler est dérivé
par Taylor multivarié, vrais moments gaussiens, télescopage conditionnel et
consistance des primitives ; aucun résidu nul ni formule d’Itô n’est une
hypothèse. La filtration naturelle entière est traitée par séparation des
mesures, pas seulement par une classe finie de tests du passé.

La comparaison discrète tuée est également prouvée : l’excès positif de la
loi tuée sur une référence finie est majoré par la somme des vrais défauts
positifs des transitions, restreints au domaine d’arrivée. **Leur convergence
vers zéro pour la courbe régularisée reste ouverte** ; Taylor faible ne donne
pas à lui seul un contrôle de variation totale/partie positive des mesures.

Validation centrale : **5 383 tâches de compilation, 5 831 signatures et
6 175 contrôles d'axiomes**, tous réussis. Le lot enregistré comprend 71 modules,
368 déclarations publiques et 7 186 lignes. Les 1 441 sources locales sont
contrôlées sans preuve admise ni axiome ajouté. Seuls `propext`,
`Classical.choice` et `Quot.sound` apparaissent dans les dépendances.
Le contrôle valide ces énoncés, sans fermer la comparaison continue ou les
processus LSV finaux. Rapport :
[PLANAR_EULER_PATH_AUDIT.json](docs/history/PLANAR_EULER_PATH_AUDIT.json).

## Checkpoint précédent — lois régularisées et construction plane

Le sous-point **14.3.a est fermé** : `C.timeGaussianLaw` est une vraie courbe
de probabilités étroitement continue portant exactement la densité régularisée.
La trace initiale, la convergence uniforme en temps contre les tests continus
bornés et la tension uniforme sont démontrées sans moment initial du prix.
`C.timeGaussianLaw_generator_equation` établit Fokker–Planck pour ces mêmes
lois, à partir de l'équation déjà obtenue pour la densité.

Dans G0, le moment gaussien de la même courbe est maintenant uniforme à
chaque temps. Les normes des quatre coefficients sous cette courbe sont
uniformément bornées, ce qui ferme le budget local C1 uniforme en temps
des coefficients régularisés. Ce résultat utilise les budgets G0 réellement
construits ; son extension aux budgets restreints n'est pas implicite.
La racine triangulaire réelle de la covariance régularisée est aussi
construite : factorisation, mesurabilité, C1 spatial, bornes locales uniformes
et intégrabilité L2 en temps sont démontrées. Il s'agit des coefficients
de diffusion ; cela ne construit pas encore leurs trajectoires.

La chaîne gaussienne plane existe désormais pour des paramètres de pas
boréliens, sans moment initial. Les caractéristiques moyennes et quadratiques
de ses vrais noyaux sont prouvées. Il reste à choisir ces paramètres à partir
des coefficients régularisés, contrôler les trajectoires interpolées et
passer au problème de martingale.

L'implication de non-explosion depuis des lois tuées dominées est démontrée
avec de vraies coupures lisses : les masses vivantes tendent vers un, les
tests mesurables bornés identifient la loi limite, et les masses sont raccordées
aux événements de survie. **La comparaison absorbante donnant la domination,
les processus locaux et leurs identités de Dynkin restent à construire.**
Ce sont des obligations amont explicites, pas des hypothèses du théorème final.

Les points 14 et 15 restent donc ouverts. Les résultats sur les browniens
à partir de conducteurs donnés et sur la vraie martingale à partir d'un
prix déjà localement martingale restent à appliquer aux futurs processus LSV.

Validation centrale : **5 310 tâches de compilation, 5 463 signatures et
5 807 contrôles d'axiomes**, tous réussis. Le lot ajoute 17 modules,
93 déclarations et 1 665 lignes. Les 1 370 sources locales contrôlées ne
contiennent aucune preuve admise ni axiome ajouté ; seules les dépendances
standard `propext`, `Classical.choice` et `Quot.sound` apparaissent.
Rapport : [REGULARIZED_LAW_PLANAR_AUDIT.json](docs/history/REGULARIZED_LAW_PLANAR_AUDIT.json).
Ce contrôle valide les énoncés avec leurs prémisses explicites, et ne ferme
ni la comparaison des lois tuées ni la construction des processus.

## Checkpoint précédent — browniens, conditionnement et équation régularisée

Les points 1–13 restent fermés pour la branche réelle G0. Les points 14 et
15 restent ouverts ; les résultats suivants ferment des sous-étapes précises.

- **Browniens et inversion.** Depuis les deux conducteurs locaux donnés,
  `local_drivers_exists_global_brownian_reconstruction` produit les mêmes
  W,B browniens, le compensateur croisé et leurs intégrales inverses continues,
  égales aux conducteurs sur un même événement plein pour tous les temps.
  Les arrêts, le quatrième moment, les intégrales et leur recollement sont
  démontrés. Les conducteurs ne sont pas encore construits depuis C.
- **Conditionnement.** La même densité C porte le vrai quotient conditionnel,
  identifié à une espérance conditionnelle. Le transport à un processus de
  ces marginales est vérifié, y compris l'intégrabilité du poids. Le processus
  et l'égalité de ses marginales restent des entrées du lemme de transport.
- **Fokker–Planck régularisée.** Les tests gaussiens temporels sont justifiés
  par dérivation dominée et intégrations par parties. La dualité identifie
  les quatre vrais flux convolués. `timeGaussianDensity_generator_equation`
  obtient l'équation avec covariance augmentée de epsilon I, dérive moyennée
  inchangée et donnée initiale convoluée. L'intégrabilité du générateur est
  démontrée, et chaque flux conserve son budget L1 original.
- **Régularité des coefficients moyens.** C1 en espace, minorant du
  dénominateur sur les compacts uniforme sur [0,T], puis valeurs et dérivées
  bornées par B m(t), où m est Borel, non négative et intégrable en temps.
  Aucun moment initial du prix ni continuité temporelle des coefficients
  n'est ajouté. La construction de la racine matricielle et de la diffusion
  au bon budget temporel reste à faire.
- **Budgets restreints.** Dualité Lr complète, vrais gradients de la même
  racine limite au même exposant, puis chaîne inverse faible donnant les
  dérivées L1 de p. Les vrais approximants/budgets M1–M3 restent à fournir
  pour utiliser ces lemmes dans les applications du théorème unificateur.

Contrôle central : **5 293 tâches**, **5 370 signatures**, **5 714 contrôles
d'axiomes**, tous réussis. Le checkpoint enregistre **74 modules,
277 déclarations, 6 436 lignes** supplémentaires depuis le précédent registre.
Les **1 353 sources locales** ont été examinées sans preuve admise ni axiome
ajouté. Axiomes de dépendance : `propext`, `Classical.choice`, `Quot.sound`.
Rapport : [BROWNIAN_GAUSSIAN_CONDITIONING_AUDIT.json](docs/history/BROWNIAN_GAUSSIAN_CONDITIONING_AUDIT.json).

Prochain verrou : empaqueter la courbe régularisée et ses convergences,
construire ses diffusions sans circularité de non-explosion, puis passer
à une même loi de trajectoires et au problème de martingale original.
L'audit des axiomes ne remplace pas la vérification des prémisses de ces
futurs théorèmes.

## Checkpoint précédent — fondations de la reconstruction stochastique

Le programme détaillé ci-dessous conserve les points 1–15 et précise les
sous-étapes encore ouvertes. Les points 1–13 restent fermés pour la branche
réelle G0 ; ni le point 14 ni le point 15 n'est déclaré terminé.

`WholeSpaceGaussianRegularization` lisse la vraie courbe de lois et les
quatre coefficients contre son occupation. La densité est positive, de
masse un, et les coefficients moyens ont exactement les flux convolués.
La covariance moyenne est positive. `SpatialGaussianHeatEquation` prouve
l'identité de chaleur du noyau explicite, mais l'équation FP régularisée et
ses diffusions ne sont pas encore construites.

`LocalizedNormalizedPair` construit les intégrales normalisantes de deux
conducteurs locaux fournis. `LocalizedNormalizedTrueMartingales` retire
les localisateurs : W, B, W²−t, B²−t et WB−int rho sont de vraies martingales
pour les mêmes objets. La preuve ne suppose ni intégrabilité uniforme ni
moment d'ordre quatre. Il reste la caractérisation brownienne et surtout
la construction des conducteurs LSV par superposition.

`C.price_expectation` démontre la conservation du premier moment du prix
pour la courbe globale réellement construite, à tous les temps. Le passage
au test exponentiel utilise des coupures et le même moment initial, sans
moment supérieur. `C.price_martingale` en déduit la vraie martingale pour
un processus de marginales C dont le prix est déjà martingale locale.
Cette dernière prémisse reste explicitement ouverte pour la reconstruction.

Pour les budgets restreints du point 15, les multiplicateurs du score commun
et la vraie dérivée centrée du flux passent à la limite. La dualité Lp est
commencée par la mesure signée et sa représentation sur les tests bornés.
L'estimation exacte Lr et son application aux racines ne sont pas encore
assemblées. Aucune plage Heston ou singulière n'est déclarée fermée.

Validation centrale : **5 219 tâches de compilation**, **5 093 contrôles
de signatures**, **5 437 contrôles d'axiomes**, tous réussis. Le nouveau lot
comprend 24 modules et 93 déclarations publiques. Le contrôle de tokens
porte sur 1 283 sources locales ; aucune preuve admise ni axiome ajouté
n'a été trouvé. Seuls `propext`, `Classical.choice` et `Quot.sound`
apparaissent dans les dépendances vérifiées. Rapport :
[STOCHASTIC_RECONSTRUCTION_FOUNDATIONS_AUDIT.json](docs/history/STOCHASTIC_RECONSTRUCTION_FOUNDATIONS_AUDIT.json).
Ce rapport valide les énoncés formalisés, pas les conclusions encore ouvertes.

## Checkpoint précédent — solution globale de Fokker–Planck et racines faibles

Le point **11 est fermé pour la famille périodique réelle G0** : les racines
p_n^(1/r), 1<r<2, et les dérivées brutes satisfont les vrais budgets intégrés
uniformes sur [delta,T]. La même famille est choisie avant delta et r ;
les dérivées brutes ne sont pas changées à chaque exposant. La régularité de
la densité limite est traitée séparément au sous-point 12.7, désormais fermé.

`Classical/OriginalWholeSpaceDensity.lean` construit une même sous-suite et
une même densité globale depuis les coefficients originaux, leurs seules
dérivées permises et le moment gaussien initial du facteur. Cette densité est
borélienne, non négative, intégrable, de masse 1 presque partout en temps.
La convergence est forte dans L1 de [0,T]×R² et presque partout pour la même
sous-suite. La compacité locale, les gradients localisés, les erreurs de
mollification, les queues spatiales et le traitement de t=0 sont effectivement
raccordés : aucune compacité ni limite n'est donnée en prémisse du terminal.

`Classical/OriginalWholeSpaceWeightedProducts.lean` ajoute, pour cette même
sous-suite, la convergence forte des produits avec V_n, V_n inverse, eta_n
inverse et b_n, ainsi que toutes leurs puissances entières. Les moments et
la convergence des coefficients sont dérivés des données originales.
Le représentant de v garde sa dépendance en x ; aucune dérivée de b ni
aucune dérivée de rho en x n'est ajoutée. Les marginales et les numérateurs
conditionnels sont raccordés par `OriginalWholeSpaceMarginalConvergence` ;
les flux b_n p_n et eta_n² p_n par `OriginalWholeSpaceFactorFlux`.

`Classical/OriginalWholeSpaceLaw.lean` construit la courbe étroitement continue
avec cette même densité et cette même sous-suite : trace initiale, convergence
uniforme des tests continus bornés, égalité des mesures de tranche presque
partout en temps et égalité exacte de la mesure d'occupation. La marginale prix
est identifiée à chaque temps à une diffusion scalaire réellement construite.
`OriginalPositivePriceMarginal` déduit sa stricte positivité du terminal scalaire
à densité positive. La continuité spatiale de a est la convention de représentant
H1 du livre ; elle n'est pas remplacée par une régularité en temps.

`Classical/OriginalWholeSpaceFluxCore.lean` construit depuis les seules données
originales un même objet C portant la densité et la courbe, puis un M borélien
positif fini, le quotient conditionnel, la masse calibrée et la convergence L1
du flux v_n p_n/M_n. Les fibres où la marginale approchée est nulle sont traitées
explicitement. La positivité de la marginale limite est déduite, non supposée.
Les flux facteur b_n p_n et eta_n² p_n convergent pour les mêmes objets.

`OriginalWholeSpaceGeneratorFlux` raccorde désormais aussi les multiplicateurs
bornés du générateur et le flux mixte, pour la même sous-suite et la même p.
Leur mesurabilité, leurs bornes et leur convergence sont démontrées depuis les
coefficients originaux. `OriginalCenteredGeneratorFluxes` et
`OriginalCenteredWeakEquation` identifient les quatre vrais flux périodiques
recentrés et leur équation sur les tests compacts.
`OriginalWholeSpaceFokkerPlanck` ferme le passage de cette équation à la limite :
les termes temporels, les quatre flux et la trace initiale concernent la même
densité et la même courbe de lois. Son terminal part des hypothèses originales,
sans supposer de solution ni de convergence.

Au sous-point 12.7, les deux directions sont maintenant raccordées :
`OriginalWholeSpaceFactorRoots` et `OriginalWholeSpacePriceRoots` construisent
les vrais dérivés faibles et les gradients de p^(1/r) pour tous 1<r<2,
chaque delta>0 et la même densité. La dérivée brute est choisie avant r.
La direction prix utilise le vrai poids p M² I/V. Ses moments approchés,
sa convergence L1 et sa stricte positivité sont déduits des hypothèses G0 ;
aucun budget, dérivé limite ni convergence du score n'est supposé.
`original_whole_space_regular_fokker_planck` assemble effectivement les
racines et l'équation pour la même C. `C.law_equation` donne aussi l'évolution
intégrée contre le vrai générateur à tous les temps, y compris les extrémités. Cette route utilise les moments de tous ordres de G0 ;
elle ne dispense pas de préserver les budgets restreints du point 15.

Pour 14, `LocalizedVariableBracketFiniteCompensator` construit maintenant
l'intégrale réelle d'un intégrande progressif non borné d'énergie espérée
finie, pour un conducteur continu dont W et W²−int theta sont martingales.
Le compensateur est la vraie intégrale de U² theta. Le crochet variable peut
être non borné ou nul. `LocalizedLocalDriverContinuousIntegral` étend maintenant cette construction
aux martingales locales et à une énergie finie seulement presque sûrement :
arrêts, intégrales arrêtées compatibles, recollement et compensateurs réels
sont construits. `LocalizedVectorContinuousIntegral` ajoute les arrêts communs
et les trois compensateurs réels de deux intégrales locales. Le conducteur
reste une donnée ; ni la superposition ni les processus LSV globaux ne sont
construits par ce bloc. La normalisation brownienne et le raccord aux prédicats
standards de martingale locale restent distincts.

Validation centrale de ce bloc : **5 195 tâches de compilation**, 5 000
contrôles de signatures et 5 344 contrôles d'axiomes, tous réussis. Le lot
nouvellement enregistré comprend 71 modules et 189 déclarations publiques.
Les 1 258 sources locales contrôlées ne contiennent aucune preuve admise ni
axiome ajouté ; seuls `propext`, `Classical.choice` et `Quot.sound`
apparaissent. Les hypothèses des terminaux analytique et régulier ont été
relues : leurs objets C, dérivées, flux et équations sont des conclusions.
Rapport : [GLOBAL_FOKKER_PLANCK_ROOTS_AUDIT.json](docs/history/GLOBAL_FOKKER_PLANCK_ROOTS_AUDIT.json).
La validation concerne les énoncés formalisés ; elle ne ferme ni la
superposition ni les applications du théorème unificateur encore ouvertes.

## Checkpoint précédent — gradients faibles et contrôle temporel global

`Classical/ActualWeakPriceRootEstimate.lean` fournit maintenant la vraie
estimation du gradient prix de la même densité faible. Elle utilise le score
scalaire, la dissipation centrée et le moment de w^(-beta), beta=r/(2-r).
La règle de chaîne facteur et son estimation sont également démontrées.
Les constantes de la construction sur tore fixé ne subsistent pas dans ces
estimations de tranche. Leur intégration temporelle et leur instanciation
uniforme à la famille commune restent en cours : le point 11 n'est pas encore clos.

Le sous-point **12.3 est fermé pour les tests compacts** par
`Classical/OriginalCenteredMomentTimeBound.lean` et
`Classical/OriginalCompactTestTimeModulus.lean`. Depuis les coefficients
originaux et le moment gaussien initial du facteur, ils construisent un
contrôle |int phi dmu_n(t)-int phi dmu_n(s)| <= M C |t-s|, pour tous s,t dans
[0,T] et tous les tores contenant le support du test. C est choisi avant n,
la solution sélectionnée et le test. Le support, les bornes des dérivées et
le préfixe fini exceptionnel sont eux-mêmes construits pour chaque test lisse
compact. Aucune borne uniforme de b ni moment initial du prix n'est ajouté.

Les queues L1 des densités centrées, les translations faibles, l'erreur de
mollification espace-temps et un lemme de compacité par approximants
éventuellement équicontinus sont compilés. Leurs hypothèses doivent encore
être assemblées pour les densités localisées effectives. La diagonale et la
densité limite globale ne sont pas encore construites. En particulier, on ne
suppose pas la continuité étroite des lois recentrées aux petits indices :
leurs représentants comportent des coutures, et le préfixe fini est traité
séparément dans L1.

Pour le point 14, `LocalizedLocalEnergyCompensator.lean` ferme la localisation,
l'arrêt, la compatibilité et le recollement en une intégrale locale continue,
pour un conducteur continu presque sûrement tel que W et W²-t sont des
martingales. Les vrais processus arrêtés et leurs compensateurs sont
identifiés. Les crochets variables et la superposition LSV restent ouverts.

Validation complète : **5 046 tâches de compilation**, 4 596 contrôles de
signatures et 4 940 contrôles d'axiomes, tous réussis. Le bloc porte sur 53
modules et 201 déclarations publiques. Les 1 111 sources locales contrôlées
ne contiennent aucune preuve admise ni axiome ajouté ; seules les dépendances
standard `propext`, `Classical.choice` et `Quot.sound` sont rapportées.
Rapport : [GLOBAL_COMPACTNESS_FOUNDATIONS_AUDIT.json](docs/history/GLOBAL_COMPACTNESS_FOUNDATIONS_AUDIT.json).
Ce checkpoint ne valide pas le théorème global encore incomplet.

## Checkpoint précédent — points 9 et 10 fermés pour la branche réelle G0

`Classical/OriginalUniformEntropyEstimates.lean` déduit maintenant les budgets
uniformes des sources J, H et Hx, puis les bornes d'entropie et de dissipation,
des coefficients originaux et du moment initial du facteur. Les dérivées
faibles utilisées sont exactement a_x, a_xx, eta_y, ell_x, ell_y et rho_y.
La dépendance de v en x est conservée ; aucune dérivée de b, de rho en x,
ni régularité temporelle des coefficients n'est ajoutée.

La coercivité est établie pour les fibres de la même densité faible, à partir
de son identité de dérivée espace-temps. Les sources ne sont plus des budgets
fournis au théorème final : J est bornée par C(1+1/t), H et Hx par des constantes
communes. La comparaison BV donne les bornes sur chaque [delta,T], y compris
la trace terminale et l'intégrale de la dissipation. Les constantes sont
choisies avant n, le système sélectionné et sa limite.

`Classical/OriginalPeriodicEntropyFamily.lean` construit une famille unique
S_n, L_n et r_n depuis les coefficients originaux. Elle est choisie avant
delta : les estimations sur différents intervalles concernent donc réellement
les mêmes densités et les mêmes champs de dissipation. Cela ne construit pas
encore leur limite commune sur l'espace entier.

Pour le point 14, les six modules `LocalizedPredictable*.lean` construisent
désormais les intégrales des intégrandes progressifs bornés puis d'énergie
finie. L'approximation prévisible est démontrée ; elle n'est plus fournie au
constructeur. Le conducteur reste une martingale carrée dont le compensateur
est t. La superposition et la reconstruction depuis l'équation de Fokker–Planck
ne sont pas closes par ces résultats.

Validation de ce checkpoint : compilation complète réussie (**4 994 tâches**),
4 406 contrôles de signatures et 4 750 contrôles d'axiomes, tous réussis.
Les 1 066 sources locales contrôlées ne contiennent aucun `sorry`, `admit`,
`axiom`, `unsafe` ou `native_decide` hors commentaires et chaînes ; seuls
`propext`, `Classical.choice` et `Quot.sound` apparaissent dans les dépendances.
Rapport : [UNIFORM_ENTROPY_CLOSED_AUDIT.json](docs/history/UNIFORM_ENTROPY_CLOSED_AUDIT.json).

Avancées compilées séparément depuis ce checkpoint : la règle de chaîne faible
facteur et son estimation quantitative (`Classical/ActualWeakFactorRoot`),
le produit/quotient faible prix et son identification au champ de dissipation
(`Classical/ActualWeakPriceQuotient`), la tension uniforme des lois jointes et
les queues des densités centrées (`Classical/OriginalUniformDensityTails`).
Le transfert presque partout en temps entre lois et densités donne aussi la
masse exacte du flux calibré et les budgets réels de variance et de dérive
(`Classical/OriginalUniformLawCoefficientBudgets`). Le contrôle générique des
translations spatiales L1 depuis les dérivées faibles est compilé dans
`Classical/WeakGlobalTranslations`. Ces résultats ne ferment pas encore les
points 11 et 12 : restent notamment la borne uniforme du gradient prix,
l'application temporelle du budget générateur et la compacité commune.
Ils devront être intégrés au prochain audit global.

## Checkpoint précédent — moments effectifs et entrée uniforme (4 novembre 2026)

Les moments gaussiens sont maintenant raccordés à la famille construite depuis
les coefficients originaux, à chaque temps pour ses lois et presque partout en
temps pour la même densité. `Classical/OriginalTimewiseMomentBudgets.lean`
en déduit les puissances réelles de V, V inverse, eta inverse et b.
`Classical/OriginalConditionalMomentBudgets.lean` donne ensuite les moments
de w et w inverse, de (1+K) et de K, avec une constante choisie avant n, S et L.
Aucun moment initial du prix n'est ajouté.

`Classical/OriginalInverseFactorBudget.lean` fournit le moment exact
Q_n = intégrale de p_n/eta_n² et une borne positive indépendante de n.
`Classical/OriginalUniformEntropyLower.lean` remplace la minoration dépendant
du tore par une constante commune, y compris pour le représentant BV et sa
trace finale. Le moment initial exponentiel du facteur reste celui du livre.

`Classical/ActualWeakCoercivityEntry.lean` et
`Classical/ActualUniformEntropyFromBudgets.lean` appliquent la comparaison BV
au même champ de dissipation faible. Sous les trois budgets **explicitement
fournis à ce lemme intermédiaire** (minoration C, coercivité avec Q, intégrale
de la source bornée par R sur [delta/2,T]), ils donnent des bornes explicites
pour l'entropie sur [delta,T] et pour l'intégrale de la dissipation.
Le raccordement du budget C et du moment Q est fermé. Restent l'identité de
dérivée faible sur presque toute fibre et son application à la coercivité,
ainsi que les sources J, H et Hx uniformes. Le point 10 n'est pas clos.

Trois modules génériques de coercivité faible ont également été compilés :
`WeakTorusEntropyFibres`, `WeakTorusEntropyCoercivity` et
`WeakTorusEntropyTestDensity`. Ils fournissent la borne W1,1 sur les fibres,
la coercivité utilisant le vrai moment inverse, et l'ensemble exceptionnel
commun aux tests par séparabilité C1. Ils ne remplacent pas le raccordement
des fibres au champ espace-temps effectivement construit.

Pour le point 14, neuf modules `Localized*.lean` construisent l'extension
des intégrales d'Itô à énergie finie, leurs versions continues, l'isométrie,
la borne maximale et les compensateurs quadratiques. L'existence des intégrales
des approximants bornés reste fournie au constructeur : densité prévisible,
localisation générale et superposition ne sont pas fermées.

Validation de ce checkpoint : compilation complète réussie (**4 972 tâches**),
4 340 contrôles de signatures et 4 684 commandes de contrôle d'axiomes.
Les 1 034 sources contrôlées ne contiennent aucun `sorry`, `admit`, `axiom`,
`unsafe` ou `native_decide` hors commentaires et chaînes ; les dépendances
rapportées ne contiennent que `propext`, `Classical.choice` et `Quot.sound`.
Rapport : [UNIFORM_MOMENTS_ENTROPY_AUDIT.json](docs/history/UNIFORM_MOMENTS_ENTROPY_AUDIT.json).
Cela ne constitue pas une validation du théorème global encore incomplet.

## Checkpoint précédent — point 8 raccordé (4 novembre 2026)

Le nouveau `LSV/Classical/OriginalPeriodicEntropyExistence.lean` assemble
l’existence périodique et l’entropie faible pour **la même** famille et sa
limite. Les ports `Classical/ActualEntropy*`, les coefficients duaux, les
représentants de dissipation et les tests temporels sont compilés.
`Classical/ActualEntropyEntryAssembly.lean` porte également la comparaison BV
à cette interface, mais ses constantes ne sont pas encore uniformes sur les
tores croissants.

La nouvelle minoration `actual_limit_entropy_gaussian_lower` est obtenue par
convergence de l’entropie et du second moment de la même densité. Elle ne
suppose aucune positivité stricte ni dérivée de la densité faible.

La chaîne exponentielle `Classical/OriginalUniformGaussian.lean` démontre le
moment gaussien avec des constantes choisies avant n, S, L et t. Les données
initiales et la borne unilatérale de dérive sont identifiées aux constructions
originales ; aucun moment du prix n’est ajouté. Le passage aux budgets
conditionnels et aux sources uniformes est en cours.

Compilation complète de ce checkpoint : 4 947 tâches réussies. Les contrôles
de signatures et d’axiomes ont terminé avec succès ; le checkpoint suivant
ci-dessus les complète. Les points 12–15 ne sont pas fermés par ce checkpoint.

## Programme de référence accepté — 28 octobre 2026

Ce tableau est désormais la référence du travail, avec une numérotation stable
correspondant au bilan accepté par l'utilisateur. Il prévaut sur les anciens
checkpoints conservés plus bas et dans les autres fichiers de suivi.
Les numéros indiquent l'ordre logique de la preuve ; les dépendances expliquent
que certaines étapes ultérieures soient déjà démontrées dans un cadre auxiliaire.

| Point | Objet | État actuel et critère de clôture |
| --- | --- | --- |
| 1 | Coefficients approchés | Fermé pour la branche réelle G0 : cinq familles concrètes, dérivées autorisées, bornes et convergences. Les adaptations aux autres branches relèvent du point 15. |
| 2 | Diffusion scalaire cible | Fermé pour la branche réelle G0, sous H1. Construction effective de la loi de trajectoires et de l’intégrale normalisante, Brownien, inversion de l’intégrale et EDS originale pour les mêmes objets. Existence forte dans la filtration relative complétée, unicité trajectorielle et stabilité de la norme uniforme démontrées. Densité borélienne strictement positive à chaque temps positif et noyau avec bornes gaussiennes globales ; mélanges gaussiens pour une loi initiale quelconque, sans moment ajouté. Le théorème terminal est `scalarEuler_exists_positive_gaussian_density`. |
| 3 | Données initiales | Fermé : densité périodisée positive et lisse, masse, marginale, égalité de loi, budget gaussien initial uniforme et convergence étroite vers la loi initiale. La trace de la solution globale relève du point 13. |
| 4 | Courbes scalaires q_n et scores | Fermé pour la branche réelle G0 : construction des q_n classiques positifs, scores uniformes et raccordement aux systèmes finis, tension uniforme sans moment initial, équation scalaire originale et unicité par l’énergie de résolvante. Toute la famille des lois périodiques recentrées converge uniformément en temps contre les tests continus bornés vers les marginales de la même diffusion du point 2. La densité limite strictement positive et ses bornes gaussiennes mélangées sont maintenant démontrées depuis H1, sans densité ni solution en prémisse. |
| 5 | Entropie lisse | Fermé dans le cadre auxiliaire périodique lisse : identité, intégrations par parties et inégalité, avec variance dépendant de x. L'uniformité extérieure relève du point 10. |
| 6 | Systèmes finis de Fourier | Fermé pour la famille concrète réelle G0 : à chaque n, les coefficients originaux et la loi initiale produisent toutes les grilles, leurs zéros non linéaires, leur positivité, leur masse, la marginale q_n exacte et l’entropie discrète. Le score de chaque état est identifié à celui du même q_n, avec budget uniforme en n et en discrétisation. La convergence des grilles reste distincte. |
| 7 | Limite non linéaire sur un tore fixé | Fermé pour la famille concrète réelle G0 : `original_periodic_calibrated_law` construit depuis les coefficients et la loi initiale les systèmes résolus, une limite forte commune, tous les flux, l’équation faible, la courbe de lois continue, la trace et la calibration à chaque temps. Aucune solution scalaire ou jointe n’est fournie au théorème. Les constantes restent propres au tore fixé. |
| 8 | Entropie et dissipation faibles | Fermé pour la construction périodique effective : `original_periodic_calibrated_law_with_entropy` construit depuis les coefficients originaux les mêmes systèmes, limite forte et lois, avec équation, calibration, champs faibles et inégalité pour tous les tests temporels. Les sources J, H et Hx sont identifiées pour cette même limite. Aucun prolongement temporel lisse de q n’est supposé. Uniformité extérieure aux points 9–10. |
| 9 | Moments uniformes | Fermé pour la famille concrète réelle G0. Moment gaussien, puissances des coefficients, poids conditionnels et moment inverse Q ; sources J ≤ C(1+1/t), H et Hx ≤ C dérivées des hypothèses originales. Les constantes précèdent n, S et L. Aucun moment initial du prix n'est ajouté. |
| 10 | Entropie et dissipation uniformes | Fermé pour cette même famille réelle G0. Minoration commune, coercivité faible réelle, comparaison BV, traces et borne de dissipation depuis les sources démontrées ; aucun budget de source ou de coercivité ne reste fourni au théorème final de ce bloc. Une famille S_n,L_n,r_n est choisie avant tous les delta. |
| 11 | Régularité Sobolev des racines | Fermé pour la même famille périodique réelle G0 : règles de chaîne, vrais gradients faibles, moments, scores, dissipation et intégration temporelle donnent les bornes uniformes pour tous delta>0 et 1<r<2. Les dérivées brutes sont choisies avant les exposants. Le passage de ces propriétés à la limite globale relève de 12.7. |
| 12 | Compacité sur l'espace entier | Fermé pour la branche réelle G0 : une même sous-suite et une densité globale borélienne non négative, de masse 1 presque partout en temps, convergences forte L1 et presque partout, dérivées faibles dans les deux directions et toutes les racines pour 1<r<2. Les moments du poids prix sont dérivés des hypothèses originales. |
| 13 | Équation et courbe de lois globales | Fermé pour la branche réelle G0 : le terminal `original_whole_space_fokker_planck` construit la même courbe continue, sa trace et son occupation, la cible scalaire à chaque temps, M borélien positif fini, les quatre flux et l'équation globale. Cela construit une solution de Fokker–Planck, sans encore reconstruire les processus LSV. |
| 14 | Reconstruction stochastique | Ouvert pour le modèle global. Depuis les données originales G0, les EDS régularisées/localisées, leurs browniens, leurs vraies intégrales et toutes les martingales du générateur sont construits sur une même loi de chemins ; ses marginales vérifient leur FP. Les lois et occupations tuées ainsi que Dynkin arrêté sont démontrés. Restent la domination par la courbe sans coupure, la non-explosion, le retrait des paramètres, puis les EDS LSV et la martingale du prix. Le quotient conditionnel et la conservation du premier moment prix sont déjà démontrés pour C. |
| 15 | Théorème unificateur et audit final | Ouvert. Vérifier chaque branche et application (dont facteurs positifs/Heston avec nu>1, E2 et variance singulière), conserver hypothèses et plages de régularité, assembler les théorèmes finaux et auditer leurs prémisses et axiomes. |

## Programme détaillé restant — ordre de la preuve

Ce programme conserve les numéros 1–15. Les points 1–13 sont fermés pour la
branche réelle G0 ; leur adaptation aux autres branches reste au point 15.
Un résultat générique avec un budget ou une convergence en prémisse ne ferme
une étape qu'après construction de cette prémisse pour la famille réelle.

### Point 11 — gradients de la même densité faible

11.1. **Démontré sur tore fixé.** Construire les dérivées faibles de p_n à partir des
systèmes finis. Ne pas confondre la dérivée en x du flux calibré F_n avec
celle de p_n. Le dérivé brut p_x est construit avant le choix des exposants.

11.2. Justifier les règles de produit, l'intégration en y et les quotients
conditionnels pour cette densité faible. Identifier la dérivée de F_n avec
le champ Dx du représentant de dissipation. Ce raccordement est désormais
compilé sur les fibres de la même densité, avec sa borne quantitative de
tranche. Les minima propres au tore servent seulement à
justifier le calcul faible, et ne doivent pas entrer dans cette borne.

11.3. **Démontré sur tore fixé.** Appliquer la règle de chaîne faible à p_n^(1/r) dans les deux directions,
avec 1<r<2. La direction facteur et l'exposant inverse exact
beta=r/(2-r) sont déjà démontrés pour le même représentant faible.

11.4. **Fermé pour la famille réelle G0.** Combiner les moments du point 9, la dissipation du point 10 et les scores
pour obtenir des bornes uniformes en n sur chaque [delta,T]. En déduire aussi
les bornes W1,1 de p_n. Aucune constante dépendant du minimum des coefficients
sur le n-ième tore ne doit subsister dans le budget uniforme.

Critère de clôture périodique : les deux dérivées faibles de p_n^(1/r) existent
et satisfont les bornes annoncées pour une seule famille, tous delta et tous r
admissibles. La conservation de ces propriétés à la limite sera vérifiée au
point 12, pour cette même densité limite.

### Point 12 — une extraction commune sur l'espace entier

12.1. **Fermé pour la famille réelle.** Recentrer les cellules et prolonger les densités par zéro. Identifier les
mesures d'occupation correspondantes ; utiliser les dérivées uniquement sur
les compacts situés dans la cellule, sans dériver le prolongement au bord.

12.2. **Fermé pour la famille réelle.** Transférer la tension uniforme jointe, déjà démontrée à tous les temps,
en contrôle uniforme des queues L1 des densités. Utiliser la tension de q_n
pour x et le moment gaussien pour y, sans moment initial du prix.

12.3. **Fermé pour la famille réelle.** Déduire de l'équation faible et des masses des flux un contrôle temporel
uniforme contre les tests spatiaux compacts. Construire les translations
temporelles nécessaires à la compacité ; ne pas supposer leur convergence.
La masse du flux calibré et les moments de variance/dérive sont démontrés.
Le budget du générateur est appliqué aux tests dont les dérivées jusqu'à
l'ordre deux sont bornées par M, avec une constante commune à n. La vraie
périodisation de chaque test est construite sans perte dans ce budget.
Pour un support fixé, tous les tores suffisamment grands conviennent.

12.4. **Fermé pour la famille réelle.** Démontrer la compacité L1 locale à l'aide des gradients et du contrôle
temporel. Route retenue : localiser les vraies dérivées avec une coupure,
appliquer la borne de translations L1, obtenir une erreur de convolution
bornée par le rayon fois le budget W1,1, puis établir l'équicontinuité des
convolutions par le contrôle temporel. Arzelà–Ascoli pour ces convolutions
et l'erreur L1 donnent la précompacité des densités. Combiner ensuite les
extractions sur les rayons, les temps delta descendant vers zéro et une
famille dénombrable d'exposants. Étendre aux autres exposants par les
estimations appropriées.

12.5. **Fermé pour la famille réelle.** Passer de la convergence locale à la
convergence L1 globale par les queues et le contrôle de (0,delta). La limite
est construite sans solution ni convergence en prémisse.

12.6. **Fermé pour cette même limite.** Choisir un représentant borélien non
négatif partout, établir sa masse 1 presque partout en temps et extraire la
convergence presque partout en conservant toutes les convergences fortes.
Les moments et produits primitifs se transfèrent sans nouvelle extraction.

12.7. **Fermé pour les deux directions, branche réelle G0.** La forte
convergence Lr des racines, les vrais dérivés faibles prix/facteur de p,
les règles de chaîne et les bornes pour tous 1<r<2 portent sur cette même p.
L'ensemble exceptionnel en temps est commun aux tests spatiaux.

- 12.7.a : l'énergie brute avec c_n=p_n M_n² I_n/V_n est déduite du
  champ centré réel et du score scalaire ;
- 12.7.b : le budget quadratique, les budgets paramétrés en beta et la
  convergence du poids sont déduits des moments conditionnels G0 ;
- 12.7.c : p_x est construit par dualité et semi-continuité de l'énergie,
  sans dérivé candidat ni convergence du score en prémisse ;
- 12.7.d : la chaîne faible produit les deux gradients de p^(1/r), avec
  le moment inverse exact beta=r/(2-r), pour tous delta et r admissibles.

La route brute prix utilise p(K+1)/w et le budget 2D+2 int q S².
Ses moments supérieurs sont disponibles dans G0. Ils ne sont pas
implicitement ajoutés aux budgets finis ni à Heston : leur traitement exact
reste une obligation explicite du point 15.

Critère de clôture : une seule sous-suite et une seule densité p, portant
simultanément toutes les convergences, les moments et les plages Sobolev.

### Point 13 — flux, équation, lois et donnée initiale

13.1. **Fermé pour les produits primitifs et les flux facteur.** Les troncatures
et moments supérieurs donnent la vraie convergence L1 de v_n p_n et b_n p_n,
des poids inverses et de leurs puissances, puis celle des marginales et des
moments en y. Le produit eta_n² p_n est identifié par multiplicateurs bornés.
Le multiplicateur rho_n du flux mixte sera traité avec 13.3.

13.2. **Fermé pour la même densité/loi réelle G0.** Construire M=(int v p dy)/q
sur les fibres pertinentes, puis sa version borélienne positive finie. La
positivité de q est déduite de la cible scalaire ; la modification de M sur
les fibres exceptionnelles ne change pas le flux. La calibration de la masse
est prouvée. L'identification comme espérance conditionnelle des futurs
processus sera reprise au point 14.

13.3. **Fermé pour les quatre flux du générateur.** La convergence forte de
v_n p_n/M_n vers vp/M, les produits de racines du flux mixte et les
multiplicateurs a_n et rho_n eta_n sqrt(a_n) sont raccordés. Leurs bornes,
mesurabilités et convergences sont dérivées des coefficients originaux.
Le flux mixte est identifié à rho eta sqrt(a v/M)p, y compris sur {p=0}.
Aucune nouvelle extraction ni dérivée de rho en x n'est utilisée.

13.4. **Fermé.** Une courbe étroitement continue est construite à tous les temps,
avec occupation égale à p, trace initiale exacte et marginale prix identifiée
à la diffusion scalaire pour chaque t. L'équicontinuité des petits indices
recentrés n'est pas supposée ; le passage est asymptotique. Le raccordement
positif utilise le même représentant H1 que l'EDS scalaire.

13.5. **Fermé pour la branche réelle G0.** Les quatre flux périodiques
recentrés sont exactement identifiés, leurs intégrales contre les tests
convergent, ainsi que le terme temporel et le terme initial.
`original_whole_space_fokker_planck` construit la solution de l'équation
non linéaire depuis les seules hypothèses originales. L'équation ne figure
pas en prémisse du terminal.

Critère de clôture : une solution déterministe de Fokker–Planck avec le vrai
quotient, la bonne courbe de lois et la bonne trace, dérivée des seules
hypothèses originales. Aucun processus stochastique n'est encore revendiqué.

### Point 14 — passer de Fokker–Planck à l'EDS

14.1. **Construction des intégrales locales fermée.** Depuis un conducteur
local M et son compensateur A=int theta, construire les arrêts, les intégrales
progressives à énergie pathwise finie, leur compatibilité et leur recollement.
Ce résultat existe désormais pour le crochet variable ; le conducteur reste
fourni, ce qui est normal pour ce lemme d'intégration.

14.2. **Covariations et arrêts communs fermés pour les intégrales locales.**
Le compensateur croisé des intégrandes non bornés, les restrictions à des
arrêts plus petits, la suite commune d'arrêts et le recollement sont
construits dans `LocalizedVectorContinuousIntegral`. L'intégrabilité de UVc
vient de c²≤theta eta et des deux énergies. Les conducteurs locaux et leurs
compensateurs initiaux restent les données de ce lemme. La conversion des
certificats explicites sur horizon compact vers le prédicat `Locally` et
leur application aux coordonnées LSV appartiennent aux raccordements 14.4–5.

14.3. **Superposition — sous-programme constructif.** L'inventaire actuel ne
trouve pas de théorème de superposition général déjà vérifié dans la base
locale ou Mathlib. Les outils scalaires sur l'espace des trajectoires et les
outils d'intégration sont réutilisables, mais ne construisent pas la loi jointe.

- 14.3.a : partir de la vraie courbe mu_t, de son équation et de ses flux
  intégrables. Régulariser conjointement la densité et les flux ; obtenir
  une densité positive et des coefficients moyens boréliens. Prouver la
  positivité de la matrice de covariance et les budgets transmis par cette
  opération. Ne pas régulariser un coefficient indépendamment de sa mesure.
  **Fermé pour G0.** La même C donne une densité gaussienne positive, ses
  coefficients moyens boréliens, la positivité de la covariance, les vrais
  flux convolués et l'équation avec covariance augmentée de epsilon I et dérive
  moyenne inchangée. `C.timeGaussianLaw` est étroitement continue, sa trace
  initiale est exacte et sa convergence vers C est uniforme en temps contre
  chaque test continu borné. Les budgets locaux C1 uniformes en temps sont
  démontrés à partir des moments G0, pas par une mise au carré d'un budget L1.
- 14.3.b : **EDS localisées construites depuis les données originales G0.**
  La vraie chaîne d'Euler aux caractéristiques intégrées, sa limite continue,
  les cinq martingales, les browniens et l'EDS sur la même P sont démontrés.
  La loi initiale convoluée est exacte. Aucune borne de moment du prix ni
  continuité temporelle n'est ajoutée. **Restent** la comparaison absorbante
  donnant la domination des lois tuées par la courbe régularisée sans coupure,
  la non-explosion et le retrait des coupures. Une loi pour des coefficients
  coupés n'a pas automatiquement les marginales de l'équation sans coupure.
  Utiliser ces marginales pour prouver la non-explosion avant leur
  identification serait circulaire. Les identités de Dynkin sont maintenant
  justifiées depuis les vraies martingales du générateur et l'arrêt optionnel.
  Sous-programme suivant, conservant la même C et les mêmes coefficients :
  1. **Fermé.** Vraies lois et occupations tuées des P_m ; Dynkin dérivée
     par les théorèmes d’arrêt optionnel vérifiés. L’arrêt plafonné à T
     ne définit pas la survie par t<tau à t=T : garder séparément l’événement
     sup_{u<=t} norm(X_u)<R.
  2. Pour h=T/N et D une boule strictement intérieure à la zone d’égalité des
     coefficients, contrôler la somme des défauts
     delta_k = (((kappa_k q_epsilon(kh)) restreinte à D) - q_epsilon((k+1)h))_+.
     `gridKilledLaw_destination_excess_bound` donne déjà le télescopage exact.
     La quantité à rendre petite est l’excès positif, pas la variation totale
     de toute la différence entre la loi tuée et q_epsilon.
  3. **Raccordement démontré conditionnellement au point 2.** La récursion
     tuée est celle de la même chaîne d’Euler ; Portmanteau sur la survie
     ouverte donne la domination lorsque les vrais défauts tendent vers zéro.
     Les temps d'observation peuvent varier avec les grilles.
  4. **Implication d'exhaustion raccordée**, à partir de la domination encore
     ouverte et de la vraie Dynkin : occupation dominée, masses vivantes,
     convergence des vraies marginales et probabilités de sortie.
     Les P_m sont distincts et sont traités mesure par mesure. Restent la
     tension/reconstruction d'une loi globale et ses identités stochastiques.
- 14.3.c : **fermée pour chaque régularisation/localisation fixée** ; établir
  encore la tension lors du retrait de ces paramètres sur l'espace des trajectoires continues par
  localisation et contrôles de déplacement, sans ajouter de moment initial
  du prix ni de borne globale aux coefficients. Extraire une même loi P.
- 14.3.d : identifier toutes les marginales de P avec mu_t, y compris t=0,
  par les évaluations continues et la convergence des courbes régularisées.
- 14.3.e : passer aux identités de martingale. Traiter les coefficients
  boréliens et non bornés par troncature, approximation contre les mesures
  d'occupation et contrôle des queues ; la seule convergence faible des lois
  ne suffit pas à passer un générateur borélien à la limite.
- 14.3.f : étendre d'une classe dénombrable de tests et de temps à tous les
  tests requis et à la filtration canonique. Fournir un théorème dont les
  seules entrées sont la courbe FP, sa covariance et leurs intégrabilités.

Critère de clôture de 14.3 : une probabilité P sur C([0,T],R²) et ses
identités de martingale effectivement construites à partir du point 13.
Une citation de Trevisan, une loi de trajectoires supposée, ou une interface
qui suppose déjà le problème de martingale ne ferment pas cette étape.
Les sous-étapes a–f forment une route à démontrer ; seules les parties
explicitement signalées ci-dessus sont acquises.

14.4. **Coordonnées et crochets.** Raccorder les certificats de localisation
aux prédicats de martingale locale utilisés pour la reconstruction. Localiser les fonctions coordonnées et
leurs produits ; déduire les martingales coordonnées et les trois
compensateurs xx, yy, xy de la covariance construite. Cette construction est
fermée pour chaque champ régularisé/localisé par le schéma d’Euler. Elle
reste à transporter au retrait des deux paramètres. Critère final : ces
objets proviennent de la loi globale de trajectoires de 14.3.

14.5. **Browniens.** Normaliser les martingales par les coefficients positifs,
justifier les intégrales malgré l'absence de minimum uniforme et démontrer
les crochets t et la covariation int rho. Appliquer la caractérisation
brownienne. Ne pas revendiquer un couple gaussien pour une corrélation aléatoire.

- 14.5.a : **démontré pour des conducteurs locaux fournis**, intégration
  des vrais inverses des racines des densités de crochet, sans minimum
  uniforme ni budget de moment inverse ; les énergies valent exactement t.
- 14.5.b : **démontré pour ces mêmes objets**, conversion des arrêts
  construits vers le prédicat `Locally`, puis suppression des localisateurs
  par Pythagore optionnel et complétude L2. Les cinq compensateurs sont de
  vraies martingales. Aucune uniformité intégrable ni borne de quatrième
  moment n'est ajoutée en prémisse.
- 14.5.c : **démontré pour les mêmes conducteurs donnés**, caractérisation
  de Lévy depuis les compensateurs et la continuité. Le quatrième moment
  des accroissements est déduit par arrêt aux niveaux et partitions ; il
  n'est pas une hypothèse. `local_drivers_exists_global_brownian_reconstruction`
  fournit les deux browniens et le compensateur croisé pour la même paire.
- 14.5.d : **ouvert pour le modèle sans régularisation**. L’application aux
  conducteurs localisés réellement issus d’Euler est maintenant démontrée
  dans `original_localized_sde_approximations`. Le retrait de la localisation
  et de la régularisation reste nécessaire pour les browniens LSV finaux.

14.6. **EDS et conditionnement.** Deux raccordements sont maintenant démontrés.
Les intégrales inverses arrêtées, puis leur recollement continu, redonnent
les mêmes conducteurs presque sûrement à tous les temps. Le vrai quotient
conditionnel de C est identifié à une espérance conditionnelle ;
`C.process_conditional_expectation` le transporte à tout processus mesurable
ayant exactement ces marginales, sans supposer l'intégrabilité de la variance
ou l'identité conditionnelle en plus. **Restent ouverts** la construction de
ce processus et des conducteurs depuis 14.3–14.4, leur identification aux
coefficients LSV et le traitement des valeurs sur les ensembles nuls dans les
branches singulières. Ces lemmes intermédiaires ne ferment pas les EDS originales.

14.7. **Calibration et martingale prix.** Transporter la marginale scalaire
à tous les temps. Identifier exp(X) comme martingale locale et prouver sa
propriété de vraie martingale sous les hypothèses initiales exactes du livre,
sans ajouter Novikov. Pour une loi initiale générale, respecter le domaine
d'intégrabilité de la conclusion martingale du livre.

- 14.7.a : **démontré**, propagation du même premier moment exponentiel
  depuis la loi initiale, puis conservation par le vrai test exponentiel
  obtenu avec coupures. `C.price_expectation` concerne la même courbe
  jointe, à chaque temps, et ne demande aucun moment initial supérieur.
- 14.7.b : **démontré comme lemme intermédiaire**, une martingale locale
  non négative avec ce moment constant est une vraie martingale. Le passage
  local-vers-supermartingale utilise les arrêts réels et Fatou, sans
  intégrabilité uniforme supposée.
- 14.7.c : **ouvert**, identifier exp(X) comme martingale locale par Itô
  pour les processus de 14.6, puis appliquer `C.price_martingale`. Ce dernier
  demande encore un processus de marginales C et sa localité ; il ne ferme
  donc pas la reconstruction à lui seul.

14.8. **Assemblage réel G0.** Produire un seul théorème qui part des coefficients
originaux et de la loi initiale autorisée, et fournit simultanément la loi de
trajectoires, les browniens, les EDS, le quotient conditionnel, la calibration
et la régularité de la même occupation. Relire les prémisses pour exclure toute
solution, convergence ou estimation qui aurait dû être construite.

Critère de clôture : existence faible réelle G0 sur l'espace entier avec
exactement les conclusions et hypothèses du livre. Ce point reste ouvert
malgré la clôture de ses outils d'intégration.

### Point 15 — théorème unificateur et audit final

15.1. **Isoler les entrées exactes du critère.** Relire (M1)–(M4) et
séparer les données autorisées des conclusions à construire : approximants
admissibles, enveloppes scalaires U_n,D_n,L_n et budgets sur les seules lois
du facteur. Conserver les bornes dépendant de delta et le gap de corrélation
local aux temps positifs, sans en imposer un à t=0.

15.2. **Refaire les estimations au budget disponible.** Construire chaque
approximant conjoint via le théorème fondamental indépendant. Déduire J,H,Hx,
l'entrée BV et les gradients des seuls budgets M2–M4. Respecter les exposants
conjugués et r<2 b/(1+b). La route prix G0 utilisant des moments de tous ordres
ne peut pas être recopiée si M3 ne les fournit pas. Un changement de preuve
est nécessaire là où ces moments dépassent le budget. À cet étage du livre,
les approximants sont déjà des solutions G0 sur la droite, avec le même
coefficient a et la même marginale q : utiliser ce score commun et les
estimations centrées au seul exposant beta, ou un passage direct par la
compacité faible des gradients Lr. Il ne faut pas réintroduire une suite de
scores différents lorsque la marginale est ici commune.

  Outils compilés : convergence L1 de S p_n et L2 de S sqrt(p_n) pour
  cette marginale commune, puis identification de la vraie dérivée centrée
  du flux. La dualité Lr est maintenant complète : représentation de la forme,
  budget exact, compatibilité locale, recollement global et passage aux
  véritables dérivées faibles de la même racine limite. La règle de chaîne
  inverse faible redonne les dérivées de p et leur norme L1 espace-temps,
  sans exposant supplémentaire : `spaceTime_density_root_and_raw_gradient_limit`.
  Restent à instancier la convergence forte, les identités faibles et les
  budgets exacts des approximants effectivement construits sous M1–M3.
  Ces lemmes génériques ne ferment donc pas encore M3, Heston ou les autres
  applications du théorème unificateur.

15.3. **Conserver ces budgets dans la limite commune.** Refaire la compacité,
les produits pondérés, la dissipation et les racines pour la même densité,
avec intégrabilité seulement en temps lorsque c'est ce que donne M2/M4.
Réutiliser la superposition vérifiée de 14 sans lui ajouter une uniformité
qui ne figure pas dans ces hypothèses.

15.4. **Coordonnées physiques et M5.** Justifier Itô, la densité transformée,
la non-atteinte des bords et les règles de chaîne locales. Pour la régularité
globale, utiliser exactement les poids M5, notamment le coefficient eta
limite dans (J eta)^(-2 beta), et non eta_n. Conserver la même plage de r.

15.5. **Facteurs positifs et Heston.** Construire les approximations et leurs
moments positifs/inverses, fournir M1–M5, puis vérifier la limite et la
non-atteinte de zéro. Pour Heston, conserver nu>1 et 1<r<2nu/(nu+1).
Une preuve sous nu>2 ou à plage réduite ne ferme pas cette étape.

15.6. **Alternative E2 et budgets exponentiels finis.** Démontrer le terme
de source impliquant (b_z)_- et sa stabilité par coupure/convolution, avec
les marges strictes exactes des exposants. Ne pas remplacer E2 par le budget
plus fort b²/eta². Revoir également les branches boréliennes/locales en temps
et leur corrélation éventuellement dégénérée au temps initial.

15.7. **Variance singulière ou nulle.** Construire ensemble variance et
corrélation compensée ; prouver les moments admissibles et les sources
uniformes à temps positif. Traiter les ensembles nuls dans les flux et la
reconstruction, puis retrouver la plage 1<r<2/(1+|theta|). Ni inverse moment
supplémentaire à t=0, ni corrélation constante non compensée ne sont ajoutés.

15.8. **Exemples du livre.** Pour chaque exemple annoncé, produire les données
M1–M5 et vérifier chaque borne requise. Un simple nom de modèle ou un renvoi
à une classe voisine ne suffit pas. Les changements de coordonnées et leurs
poids doivent correspondre aux mêmes coefficients utilisés dans l'exemple.

15.9. **Théorèmes finaux et audit.** Assembler un énoncé général et ses
applications depuis leurs seules hypothèses. Vérifier la correspondance
avec le livre, les quantificateurs, la même limite et les ensembles
exceptionnels, puis compiler la chaîne complète et contrôler les axiomes.
Les tests doivent exclure les budgets/solutions/convergences cachés dans des
structures passées en argument et les dépendances circulaires.

Critère de clôture global : aucun objet, solution, budget ou convergence
nécessaire au résultat ne reste fourni en prémisse en dehors des hypothèses
du livre. La validation des axiomes complète cet examen ; elle ne le remplace
pas.

Ordre de travail : les terminaux 12–13 et la régularisation 14.3.a sont validés.
Les trajectoires localisées et leurs browniens sont construits. Fermer maintenant
la comparaison des lois tuées et leurs identités de Dynkin, puis la non-explosion,
le retrait des localisations et enfin celui de la régularisation. Les mêmes
processus globaux devront porter les conclusions de 14.4–14.8.
La dualité Lr et la chaîne inverse des racines sont démontrées ; il faut
encore les appliquer aux familles et budgets exacts de 15.2. Les étapes 14.4–14.8 doivent utiliser
la même loi de trajectoires issue de 14.3. L'achèvement de 15 dépend du
théorème fondamental complet. Aucun pourcentage ni délai n'est déduit du
nombre de lemmes ou de lignes de code.

### Bloc scalaire terminé : points 2 et 4

Les développements qui suivent sont historiques. Les prochains raccordements
globaux concernent notamment le portage de l’entropie faible et les budgets
uniformes de la famille construite ; ils ne font pas partie des neuf étapes
scalaires désormais closes.

## Checkpoint historique — existence forte scalaire et transport effectif de l’EDS (4 novembre 2026)

`scalarSDE_exists_strong_solution` construit désormais une solution sur tout
espace portant une valeur initiale admissible et un Brownien prescrit. Il part
des mêmes données originales (H1) et d’une probabilité initiale quelconque.
Aucune solution, application solution, indépendance initiale supplémentaire,
estimation de convergence ou propriété de transport n’est supposée.

Le résultat produit une version continue mesurable B du Brownien et une
application borélienne Phi telles que X = Phi(xi, B). La trajectoire X est
adaptée à la filtration `relativeCompletedFiltration`, construite dans le même
espace mesurable : à chaque temps, elle ajoute les ensembles mesurables ambiants
égaux presque partout à un ensemble du passé. Le même bruit reste brownien
pour cette filtration. On ne suppose ni la complétude de l’espace initial,
ni la continuité en temps de a, ni un moment de la position initiale.

La preuve ferme successivement :

1. L’indépendance jointe de la valeur initiale et de tout vecteur d’accroissements,
   puis l’indépendance de la trajectoire brownienne entière.
2. L’identité de loi des couples (valeur initiale, Brownien continu) sur deux
   espaces admissibles ayant la même loi initiale.
3. Le transport de Phi, de la loi de la trajectoire, de sa valeur initiale et
   du même bruit, avec les versions des coordonnées dépendant du passé.
4. L’augmentation explicite de la filtration et la préservation du Brownien.
5. Le transport de la complétion d’Itô : les coefficients prévisibles, l’énergie
   temps–probabilité des intégrandes et les sommes stochastiques convergent
   effectivement sur le nouvel espace. L’EDS est donc vérifiée pour X.

L’unicité trajectorielle déjà démontrée s’applique à cette même filtration
et à cette même classe `IsScalarItoSolution`. L’existence forte scalaire est
ainsi établie. **L’étape scalaire 4 reste partielle à cause de la stabilité
générale.** Les étapes 5–9, notamment la densité positive et son identification
avec la cible analytique q, restent ouvertes selon le tableau ci-dessous.
Il ne s’agit pas d’une existence forte du système LSV couplé.

Validation de ce bloc : **10 modules, 37 déclarations publiques et 823 lignes**.
Compilation complète réussie (4 756 tâches), 3 381 contrôles de signatures et
3 725 contrôles d’axiomes. Les 821 sources locales ont été contrôlées sans
`sorry`, `admit`, `axiom`, `unsafe` ou `native_decide` hors commentaires et
chaînes. Les dépendances vérifiées utilisent seulement `propext`,
`Classical.choice` et `Quot.sound`. Bilan détaillé :
`/tmp/lsv-strongexist-validation.json`.

## Avancée précédente — convergence récursive et application solution mesurable (4 novembre 2026)

La comparaison de Gronwall discrète est maintenant appliquée au véritable
schéma récursif U_n, et pas seulement au schéma gelé sur la solution faible.
`scalarEuler_exists_driven_approximation` part de (H1) et d'une probabilité
initiale quelconque et produit, sur la même loi faible P et le même Brownien W,
une suite e_n >= 0 tendant vers zéro telle que

    pour tout n et tout t dans [0,T], E_P[|U_n(t) - Z_t|²] <= e_n.

Il s'agit d'une borne commune aux temps déterministes, pas d'une convergence
de E_P[sup_t |U_n(t)-Z_t|²]. Les moyennes temporelles de a conservent sa seule
mesurabilité en temps. L'annulation de la position initiale dans les différences
évite toute hypothèse de moment sur la loi initiale.

`scalarEuler_exists_measurable_solution_map` raccorde ensuite cette convergence
à la même solution de l'EDS. Il construit une version B du Brownien à valeurs
dans C([0,T], R), puis une application borélienne Phi telle que

    Phi(Z_0, B) = Z presque sûrement comme trajectoires continues.

Pour chaque t, Phi(Z_0,B)(t) possède une version borélienne fonction de
(Z_0, B arrêté en t). La preuve utilise des sous-suites de convergence en
mesure et la reconstruction des trajectoires depuis un ensemble dénombrable
dense. Elle ne prend aucune intersection non dénombrable d'événements de
probabilité un. La non-anticipation est établie à modification presque sûre
près ; aucune propriété pointwise sur tous les bruits exceptionnels n'est
revendiquée pour Phi.

Les lemmes `measurable_factor_joint_law_transfer` et
`continuous_solution_past_factor_transfer` transportent la loi jointe de
l'entrée et de la solution, ainsi que les versions adaptées à modification
près, vers toute entrée de même loi. `measurable_factor_input_recovery` vérifie
que l'entrée est récupérée depuis cette même solution transportée.

**L'étape scalaire 4 reste partielle.** Restent à démontrer l'égalité de la loi
d'entrée pour tout couple admissible (valeur initiale, Brownien), puis le
transport effectif de l'intégrale d'Itô et de l'EDS sur cet espace, avec le
traitement des filtrations complétées. La stabilité générale reste également
ouverte. Les étapes 5–9 ne sont pas fermées par ces résultats.

Validation : 12 modules  38 déclarations publiques et 1002 lignes ajoutées depuis le précédent checkpoint.
Compilation complète réussie (4 744 tâches)  3 344 contrôles de signatures
et 3 688 contrôles d'axiomes. Les 811 sources locales contrôlées ne
contiennent aucun `sorry`  `admit`  `axiom`  `unsafe` ou `native_decide`
hors commentaires et chaînes. Seuls `propext`  `Classical.choice` et
`Quot.sound` apparaissent dans les dépendances vérifiées. Bilan :
`/tmp/lsv-pathmap-validation.json`.

## Avancée précédente — Euler piloté et consistance uniforme (4 novembre 2026)

`scalarDrivenEulerPath` est une application borélienne explicite de la valeur
initiale et d'une trajectoire continue du bruit vers une trajectoire d'Euler.
La récurrence utilise les moyennes temporelles de a sur les cellules ; elle
ne remplace donc pas l'hypothèse borélienne en temps par de la continuité.
L'adaptation, la continuité de l'interpolation et sa dépendance au seul passé
sont démontrées. Aucun choix d'une loi limite n'entre dans cette définition.

`scalarEuler_exists_consistent_weak_solution` part ensuite de (H1) et d'une
probabilité initiale quelconque. Sur la même loi faible P et le même Brownien W,
il construit une suite r_n >= 0 tendant vers zéro telle que, pour tout n et t,

    E_P[|Uhat_n(t) - Z_t|²] <= r_n.

Ici Uhat_n utilise les coefficients gelés aux valeurs Z(t_k) de la solution
faible. Ce n'est pas encore le schéma récursif U_n piloté uniquement par (Z_0,W).
La preuve annule Z_0 avant les estimations L2 : aucun moment initial n'est ajouté.
Les intégrales approchées convergent grâce à leur énergie temps–probabilité,
et l'erreur de dérive découle du carré des coefficients de diffusion bornés.
La borne r_n est commune à tous les temps ; aucune vitesse n'est revendiquée.

**L'étape scalaire 4 reste partielle.** La prochaine opération est de comparer
U_n à Uhat_n par les bornes lipschitziennes des moyennes temporelles et un
Gronwall discret. Il faudra ensuite construire la limite mesurable et adaptée
depuis (Z_0,W), vérifier son EDS et le transport aux données browniennes
admissibles. La stabilité générale et les étapes 5–9 restent ouvertes.

Validation de ce bloc : sept modules, 47 déclarations publiques, 833 lignes.
La compilation complète passe (4 732 tâches). Les signatures et les axiomes
sont contrôlés par `Inspect.lean` et `Verify.lean` ; le bilan détaillé figure
à `/tmp/lsv-strong-validation.json`.

## Avancée précédente — unicité trajectorielle scalaire (4 novembre 2026)

`scalarSDE_pathwise_unique_of_brownian` prouve l’unicité trajectorielle sous
les hypothèses originales de (H1), sur un espace probabilisé quelconque :
deux solutions continues conduites par le même Brownien, avec la même valeur
initiale presque sûrement, sont égales hors d’un seul ensemble négligeable,
simultanément à tous les temps. L’intégrale utilisée est la complétion L2
`IsUniformGridItoIntegral` déjà construite. Aucune continuité temporelle de a,
aucun moment de la position initiale et aucune estimation de différence ne
sont fournis au théorème.

La preuve démontre successivement :

1. La linéarité de l’intégrale complétée et l’isométrie de sa différence.
2. L’annulation de la position initiale commune avant le passage à L2 ;
   l’intégrabilité des différences dans la mesure produit temps–probabilité.
3. Les estimations des différences de dérive et de diffusion, avec le facteur
   d’ellipticité 1/(4*a_min) pour le carré de la différence des racines.
4. L’inégalité E(t) <= C * intégrale de E(s) entre 0 et t, où
   C = T*L²/2 + L²/(2*a_min), puis Gronwall pour E seulement mesurable et bornée.
5. Le passage de l’égalité à chaque temps à l’égalité de trajectoires, à l’aide
   d’un ensemble dénombrable dense et de la continuité des trajectoires.

Les propriétés de martingale de W et W²−t, ainsi que l’intégrabilité L2 de W,
sont désormais déduites de `FiniteHorizonBrownian`. Elles ne figurent donc
pas comme hypothèses auxiliaires dans le théorème d’unicité final.
`scalarEuler_exists_pathwise_unique_solution` applique cette unicité à la
même solution faible construite depuis (H1) et une probabilité initiale
quelconque : la classe des solutions de l’énoncé est effectivement habitée.

**L’étape scalaire 4 est partielle : l’unicité trajectorielle est démontrée,
mais l’existence forte et le théorème général de stabilité restent ouverts.**
Le passage de l’existence faible et de l’unicité trajectorielle à une
construction mesurable depuis la valeur initiale et le Brownien n’est pas
supposé. Les étapes 5–9 et les points globaux 2 et 4 ne sont pas clos.

Validation : compilation complète réussie (4 725 tâches),
3 259 contrôles de signatures et 3 603 contrôles d’axiomes.
Neuf modules, 41 déclarations publiques et 888 lignes sont ajoutés.
Le contrôle lexical des 792 sources locales ne trouve aucun `sorry`,
`admit`, `axiom`, `unsafe` ou `native_decide` hors commentaires et chaînes.
Seuls `propext`, `Classical.choice` et `Quot.sound` apparaissent.
Bilan : `/tmp/lsv-uniqueness-validation.json`.


Ajout du 4 novembre : `scalarEuler_exists_weak_sde` construit maintenant
la solution faible de l'EDS scalaire originale, sur la même loi limite d'Euler
et avec le même Brownien normalisé. L'intégrale inverse est justifiée par
complétion L2, convergence des intégrandes vers sqrt(a), unicité des versions
continues et isométrie sur chaque [0,t]. Aucun moment initial ni continuité
temporelle du coefficient n'est ajouté. Les étapes 1–3 du sous-programme
scalaire sont fermées ; les points globaux 2 et 4 restent partiels.

Validation : compilation complète réussie (4 715 tâches), 3 218 contrôles
de signatures et 3 562 contrôles d'axiomes. Dix modules, 49 déclarations
publiques et 1 095 lignes ont été ajoutés. Contrôle lexical sur 783 sources
locales : aucun `sorry`, `admit`, `axiom`, `unsafe` ou `native_decide` hors
commentaires et chaînes. Seuls `propext`, `Classical.choice` et `Quot.sound`
apparaissent. Bilan : `/tmp/lsv-inversion-validation.json`.

L’existence forte, la stabilité générale, la densité strictement positive et
l’identification avec la courbe q restent ouvertes. L’unicité trajectorielle
est désormais démontrée. Aucune preuve d'existence
d'EDS ou de minoration gaussienne n'a été importée comme axiome. Voir
`SCALAR_STOCHASTIC_CONSTRUCTION_STATUS.md` pour les neuf étapes et leurs
critères de clôture.

La construction des q_n positifs et les scores uniformes sont désormais
**effectifs** : aucun q_n, score initial, minimum positif uniforme ou budget
scalaire n'est fourni au théorème final de cette étape. Les valeurs des
coefficients et les deux dérivées faibles de a sont les données originales.
La même densité porte la loi, l'occupation, les jets spatiaux, l'équation,
la donnée initiale et les scores.

Le raccordement aux **systèmes finis non linéaires** est maintenant effectif.
`ClassicalPeriodicScalarCurve.toScalarGrid` réutilise le solveur vérifié
`PeriodicScalarGrid` et ses vrais zéros non linéaires. Il ne suppose ni
équation discrète ni solution jointe. Le temps est traité par FTC avec les
dérivées unilatérales effectivement construites.

Le raccordement à la **limite non linéaire en temps continu** est lui aussi
fermé. `original_periodic_calibrated_law` applique la construction adaptée à
`ClassicalPeriodicScalarCurve`, puis instancie toutes ses données depuis les
coefficients originaux. La régularité temporelle des coefficients approchés
est démontrée par convolution ; celle de q_n reste limitée à l'intervalle
fermé avec ses dérivées unilatérales. La densité jointe, les flux, la mesure
d'occupation et la courbe continue proviennent de la même extraction.

Le bloc énergie, unicité et convergence scalaire est maintenant fermé.
`scalarCenteredLaw_exists_whole_sequence_limit` construit depuis les seuls
coefficients originaux et la probabilité initiale une courbe continue q,
sa densité borélienne, sa bonne trace et l'équation scalaire originale.
Toute la suite recentrée converge uniformément en temps contre chaque test
continu borné. La densité vérifie la borne issue des scores
1 + C (1 + (1/t)^(1/2)), et cette borne fournit L2 jusqu'à zéro.

`scalar_resolvent_energy_evolution` déduit l'identité temporelle de l'énergie
totale à partir de la PDE testée, des primitives L1 et d'une règle de chaîne
par partitions symétriques. L'identité et l'intégrabilité de sa source ne
sont plus des prémisses du théorème d'unicité. Le passage au temps zéro
utilise la continuité de l'énergie et la source L1, sans densité initiale.
`scalar_score_density_curve_unique` conclut par Gronwall dans la classe
`HasScalarScoreDensityCurve`, que les approximations effectives fournissent.
Cette classe contient l'équation originale et la borne déjà démontrée,
aucune identité d'énergie ni solution supplémentaire.

Il reste l'identification de cette solution de PDE à la loi de la diffusion
scalaire cible, désormais construite au sens faible au point 2, ainsi
que la positivité stricte de sa densité. L'unicité obtenue n'est pas annoncée
pour des solutions de PDE arbitraires sans la borne de densité démontrée.
Le point 4 reste donc partiel selon son critère initial, malgré la clôture
de l'unicité analytique et de la convergence sans extraction.

Le portage de la chaîne ultérieure d'entropie faible (point 8) reste distinct
de l'existence et de l'identification des flux désormais fermées au point 7.

La comparaison par Riccati, les moments pairs et l'interpolation utilisent
maintenant les dérivées effectivement construites. Leur constante est choisie
avant le tore, la courbe et la donnée initiale ; elle ne dépend que des bornes
primitives et de l'exposant. Les autres constantes de régularité sur un tore
fixé peuvent toujours dépendre de n.

### Règles de suivi

- Garder cette numérotation dans les comptes rendus et mettre ce tableau à jour
  à chaque étape substantielle ; ne pas recréer un programme concurrent.
- Distinguer un lemme générique, son application à une famille effective et le
  théorème global. Une donnée supposée dans un énoncé auxiliaire n'est pas une
  donnée construite depuis les hypothèses originales.
- Ne renforcer aucune hypothèse du livre ; conserver la dépendance de v en x,
  l'absence de dérivée de rho en x et de b dans la branche concernée, ainsi que
  les plages d'exposants de chaque application.
- Ne marquer un point fermé qu'après preuve des obligations requises,
  compilation et contrôle des prémisses/axiomes. Une étape partielle reste
  partielle même si ses modules compilent sans sorry.
- Ne pas recommencer les points fermés sauf dépendance incompatible ou lacune
  précise constatée. Signaler toute réouverture et sa raison.
- Rapporter le point travaillé, le résultat effectivement vérifié et les
  obligations encore ouvertes ; ne pas déduire un pourcentage des lignes de code.

## Point 4 — énergie totale, unicité et convergence sans extraction (3 novembre 2026)

**Résultats dérivés des hypothèses originales ; point 4 encore lié au point 2.**

- `ScalarResolventTimeL1` et `ScalarResolventPrimitive` justifient Fubini
  jusqu'à zéro et déduisent la vraie primitive du potentiel de tous ses
  tests lisses. Les ensembles exceptionnels spatiaux peuvent dépendre du
  temps ; aucune intersection non dénombrable n'est prise.
- `ScalarBoundedDensityPairing` permet de tester cette primitive par la
  densité bornée d'un autre instant. La continuité du couplage avec un test
  L1 découle de la continuité étroite et d'une approximation par fonctions
  continues compactes.
- `SymmetricEnergyChain`, `ScalarResolventCrossEnergy` et
  `ScalarDensityEnergyChain` prouvent la règle de chaîne de l'énergie
  croisée par télescopage exact puis convergence dominée. Aucun coefficient
  n'est différentié en temps.
- `ScalarResolventDifferenceTime` fournit le champ de la différence à
  partir des deux PDE. `ScalarEnergyInitialTrace` traite la trace en zéro.
  `ScalarResolventEnergyEvolution` assemble l'identité totale et Gronwall.
- `ScalarWholeLineUniqueness` vérifie toutes ces prémisses avec les bornes
  effectivement issues des scores, puis construit la solution unique dans
  cette classe depuis les coefficients originaux.
- `ScalarSubsequenceCompactness` et `ScalarWholeSequenceConvergence`
  traitent chaque sous-suite, reconstruisent pour sa limite la même classe
  de densités et appliquent l'unicité. La convergence de la suite entière
  est démontrée ; elle n'est plus simplement annoncée comme conséquence.

Les restrictions du livre sont conservées : a peut être seulement Borel en
temps, la loi initiale peut être singulière et n'a besoin d'aucun moment
supplémentaire. Les champs conditionnels de la PDE jointe ne sont pas
confondus avec cette unicité de l'équation scalaire linéaire.

Validation : voir le bilan courant du README et les journaux
`/tmp/lsv-scalar-closure-*`.

## Historique — tests de résolvante, évolution faible et Gronwall conditionnel (2 novembre 2026)

Ce checkpoint décrit l'état antérieur ; le bloc du 3 novembre le remplace.


**Bloc vérifié ; demande partiellement réalisée, point 4 toujours partiel.**

1. `ScalarResolventTests` construit Rφ=K*φ pour φ lisse compact. La convolution
   est C∞, ses deux premiers jets sont bornés, (Rφ)''=Rφ-φ, et (Rφ)'=Rφ'.
   L'équation bornée précédente s'applique donc avec toutes ses prémisses
   déchargées. Fubini identifie les moments à ceux du potentiel des mêmes lois.
2. `ScalarIntegralProductRule` déduit l'absolue continuité et la règle de
   produit intégrée de véritables équations intégrées avec sources L1.
   `ScalarResolventTestEquation` les applique à chaque moment de résolvante,
   y compris à la différence de deux courbes. Le carré obtenu est celui du
   moment scalaire, **pas** l'énergie spatiale E(mu,nu).
3. `ScalarResolventTimeField` et `ScalarResolventDensityTime` construisent
   Gf(x)=∫exp(x-y)1_{x<=y}f(y)dy et F_f=(Gf-f)/2. La contraction L2 de G,
   les dualités et la mesurabilité jointe sont prouvées. Pour f=a p,
   les équations contre tous les tests sont celles de u_t=F_f ; F_f est L2
   sur (0,T)×R. La trace à zéro utilise la mesure initiale, sans densité initiale.
4. `ScalarWholeLineResolventTemporal` conserve q, p, C et la sous-suite
   réellement construits depuis les seules données originales et ajoute ces
   propriétés. Il ne reçoit aucune solution, source temporelle ou estimation
   d'énergie comme donnée supplémentaire.
5. `ScalarResolventDensityEnergy` identifie E=∫(p-r)(u_mu-u_nu).
   `ScalarResolventEnergyPairing` établit exactement
   2∫F_{a(p-r)}(p-r)=∫a(p-r)(U-U'-(p-r)). Le défaut diagonal des deux noyaux
   unilatéraux est traité explicitement par la non-atomicité de Lebesgue,
   après identification des densités. `ScalarResolventEnergySource` déduit
   l'intégrabilité temporelle de cette source jusqu'à zéro des budgets L2.
6. `ScalarResolventGronwall` prouve l'implication E<=C∫E => E=0 pour E continue
   positive, et l'égalité des lois par séparation de l'énergie.
   `scalarResolvent_unique_of_energy_evolution` utilise l'estimation spatiale
   déjà vérifiée pour C=5 amax, mais son hypothèse `hevolution` est encore
   explicite. **Cette hypothèse n'est pas actuellement déduite de la PDE.**

**Obligation précise restante dans cet argument :** démontrer, à partir des
équations faibles et des champs L2 précédents, la règle de chaîne
E(t)-E(0)=2∫_0^t∫F_{a(p-r)}(p-r). Il faut justifier les tests dépendant de la
solution, par exemple par régularisation temporelle et passage à la limite.
L'égalité spatiale de la source et les carrés des moments testés ne ferment
pas cette étape. Une fois cette identité obtenue, les lemmes de Gronwall sont
prêts à être appliqués. La convergence de la suite entière et l'identification
à l'EDS cible demeurent aussi des obligations du programme, distinctes.

Validation : dix modules, 48 déclarations ; compilation complète réussie
(4 578 tâches), 2 700 commandes de contrôle de signature et 3 044 d'axiomes.
Seuls `propext`, `Classical.choice` et `Quot.sound` apparaissent. Les 669
sources du projet et les deux fichiers d'audit ont été contrôlés hors
commentaires et chaînes : aucun `sorry`, `admit`, `axiom`, `unsafe` ou
`native_decide`. Journaux : `/tmp/lsv-resolvent-temporal-full-build.log`,
`/tmp/lsv-resolvent-temporal-signatures.log`,
`/tmp/lsv-resolvent-temporal-axioms.log`,
`/tmp/lsv-resolvent-temporal-source-audit.log`.

## Point 4 — énergie de résolvante et dérivées faibles (2 novembre 2026)

**Progrès vérifié, point 4 toujours partiel.** Les neuf modules du bloc
`ScalarResolventFeature` à `ScalarWholeLineResolvent` ajoutent la positivité,
la séparation, les estimations spatiales et leur raccordement à la densité
scalaire concrète. Aucune hypothèse de moment initial n'est ajoutée.

- Les fonctions g_x(s)=exp(s-x) 1_{s<=x} donnent exactement
  K(x-y)=∫g_x(s)g_y(s)ds. Fubini est justifié, aussi pour des probabilités
  singulières. Pour G_mu(s)=∫g_x(s)mu(dx), l'énergie vaut
  E(mu,nu)=∫(G_mu-G_nu)^2. Elle est positive et nulle si et seulement si
  mu=nu. L'implication vers l'égalité des lois utilise l'identité de Green
  déjà prouvée, et non la seule positivité ponctuelle du noyau.
- Les masses des lignes et colonnes du noyau unilatéral sont calculées et
  égales à un. La contraction L2 est prouvée sur R entier par Fubini et
  Cauchy--Schwarz ; aucune masse finie de la mesure de Lebesgue n'est utilisée.
  Elle donne ∫(u_mu-u_nu)^2 <= E(mu,nu).
- L'intégration par parties des primitives exponentielles compactement
  supportées donne G'=G-mu et u'=G-u en distributions. Si mu a pour densité
  p, la seconde dérivée faible est u''=u-p. Les champs proviennent tous de
  la même loi. Leur intégrabilité et leurs propriétés de dérivées faibles
  sont explicitement établies dans `HasWeakScalarDerivative`.
- Les différences de gradients satisfont ∫(u'_mu-u'_nu)^2 <= 4E. En posant
  V=(u_mu-u_nu)-(u'_mu-u'_nu), on obtient ∫V² <= 10E. Ces constantes ne sont
  pas revendiquées optimales.
- `scalarResolvent_generator_form_bound` démontre l'estimation spatiale
  ∫a w(V-w) + (amin/2)∫w² <= 5 amax E pour w dans L2 et amin<=a<=amax,
  avec a seulement mesurable. **Ce lemme ne dit pas encore que cette forme
  est la dérivée temporelle de E.** Dans son application future, w devra
  être la différence des densités des deux courbes.
- `scalarCenteredLaw_exists_resolvent_density_curve` part des mêmes seules
  hypothèses originales que le résultat L2 précédent. Il conserve la courbe,
  la densité borélienne, la trace initiale, la sous-suite, les convergences et
  l'équation intégrée, et ajoute les deux dérivées faibles de son potentiel
  dans L2 à chaque temps positif. Le budget L2 de chaque tranche est déduit
  de sa masse et de sa borne de densité ; il n'est pas ajouté comme prémisse.

**Progrès ultérieur :** les tests compacts peuvent maintenant être remplacés
par tout test C∞ borné dont les deux premières dérivées sont bornées ; voir
le checkpoint correspondant. L’application aux tests de résolvante est
désormais fermée dans le bloc temporel ci-dessus ; l’identité d’énergie
spatiale totale en temps reste ouverte.

**Prochain travail nécessaire après le bloc temporel ci-dessus :** déduire
l’identité d’énergie spatiale totale au niveau faible, puis appliquer les
lemmes de Gronwall avec la trace initiale déjà prouvée.
L'unicité, la convergence de toute la suite et l'identification à l'EDS
scalaire cible restent ouvertes. La construction de l'EDS relève toujours
également du point 2 ; le critère de clôture n'est pas réduit.

Validation : neuf modules, 50 déclarations enregistrées. La compilation
complète a réussi (4 565 tâches), ainsi que les 2 640 contrôles de signatures
et les 2 984 commandes d'audit des axiomes. Seuls `propext`, `Classical.choice`
et `Quot.sound` apparaissent. Les 657 sources contrôlées, hors commentaires
et chaînes, ne contiennent aucun `sorry`, `admit`, `axiom`, `unsafe` ou
`native_decide`. Journaux : `/tmp/lsv-energy-spatial-full-build.log`,
`/tmp/lsv-energy-spatial-signatures.log`, `/tmp/lsv-energy-spatial-axioms.log`
et `/tmp/lsv-energy-spatial-source-audit.log`.

## Point 4 — extension aux tests bornés (2 novembre 2026)

`ScalarBoundedTestApproximation` construit f_n = chi_n f, avec support compact,
régularité C∞, convergence ponctuelle des jets d'ordres 0, 1 et 2 et borne
commune de ces jets. L'égalité locale éventuelle à f justifie la convergence
des dérivées ; aucune convergence des dérivées n'est supposée.

`ScalarBoundedTestEquation` en déduit la convergence des intégrales contre
une probabilité quelconque et celle des intégrales du générateur scalaire.
Deux applications de la convergence dominée, en espace puis en temps,
donnent `scalar_continuous_equation_bounded_test` : toute courbe continue de
probabilités satisfaisant l'équation intégrée pour les tests compacts la
satisfait aussi pour les tests C∞ bornés à deux dérivées bornées, à chaque
temps de [0,T]. Le coefficient reste Borel en temps et borné ; aucun moment
initial ni aucune dérivée supplémentaire du coefficient n'intervient.

À ce checkpoint, seule l'extension des tests était prouvée. Le bloc temporel
plus récent ci-dessus construit et applique maintenant les tests de résolvante.
Il reste la règle de chaîne pour l'énergie spatiale totale avant l'unicité.
**Le point 4 reste partiel.** Les obligations du point 2 sont inchangées.

Compilation complète réussie (4 567 tâches). Deux modules et 12 déclarations
ajoutées ; les 2 652 contrôles de signatures et 2 996 contrôles d'axiomes ont
réussi. Seuls `propext`, `Classical.choice` et `Quot.sound` apparaissent.
Les 659 sources contrôlées, hors commentaires et chaînes, ne contiennent
aucun `sorry`, `admit`, `axiom`, `unsafe` ou `native_decide`. Journaux :
`/tmp/lsv-bounded-tests-full-build.log`,
`/tmp/lsv-bounded-tests-signatures.log`, `/tmp/lsv-bounded-tests-axioms.log`,
`/tmp/lsv-bounded-tests-source-audit.log`.

## Point 4 — L2 jusqu'à zéro et outils de résolvante (2 novembre 2026)

**Progrès concret, point 4 toujours partiel.** La construction depuis les
seules données originales est prolongée par
`scalarCenteredLaw_exists_L2_density_curve`. Pour la même courbe, la même
densité et la même sous-suite, p et a p appartiennent à L2((0,T)×R).
La donnée initiale peut rester une probabilité singulière arbitraire.

- `ScalarWholeLineL2` prouve d'abord ∫p(t,x)² dx ≤ 1+C(1+t^(-1/2))
  à partir de la masse un et de la borne ponctuelle presque partout.
  L'intégrabilité de la puissance -1/2 en temps et Fubini donnent le
  budget sur tout (0,T), puis la borne originale de a donne celui du flux.
  Le théorème concret conserve la trace initiale, la convergence uniforme
  en temps des moments continus bornés et l'équation intégrée.
- `ScalarResolventEnergyTrace` définit K(x)=exp(-|x|)/2, son couplage
  B(μ,ν) et E(μ,ν)=B(μ,μ)+B(ν,ν)-B(μ,ν)-B(ν,μ). La continuité du
  produit de probabilités puis celle des intégrales de fonctions continues
  bornées prouvent la continuité de E. Deux courbes ayant la même trace
  initiale ont ainsi E(t) tendant vers zéro, sans hypothèse L2 à t=0.
- `ScalarResolventGreen` calcule les primitives exponentielles sur les
  deux demi-intervalles. Le saut de dérivée du noyau à zéro donne exactement
  φ(0), puis une translation donne ∫K(x-y)(φ(x)-φ''(x)) dx=φ(y).
  Aucune dérivabilité du noyau au point de raccord n'est supposée.
- `ScalarResolventPotential` applique Fubini avec une domination démontrée
  pour obtenir (1-d²/dx²)(K*μ)=μ au sens des distributions pour toute
  probabilité μ. Son potentiel est continu et compris entre zéro et 1/2.
- `ScalarResolventIdentification` identifie B avec l'intégrale du potentiel
  et E avec la différence des deux couplages. L'identité de Green et les
  tests lisses compacts prouvent que deux potentiels égaux presque partout
  déterminent la même probabilité.
- `ScalarResolventIntegrable` calcule la masse un du noyau et prouve, par
  Fubini, que K*μ est intégrable de masse un, puis dans L2. Ces résultats
  s'appliquent notamment à une masse de Dirac.

**État de ce checkpoint historique :** la positivité et les contrôles
spatiaux de E, encore absents lors de cette étape, sont maintenant démontrés
dans le bloc précédent. Son évolution temporelle, l'unicité et
l'identification à l'EDS cible restent ouvertes. Ni solution de l'EDS ni
inégalité d'énergie temporelle n'a été ajoutée aux hypothèses du résultat
concret. Les points 2 et 4 restent partiels.

Validation : six modules nouveaux et 35 déclarations enregistrées.
Compilation complète réussie (4 553 tâches), 2 590 signatures vérifiées et
2 934 contrôles d'axiomes. Seuls `propext`, `Classical.choice` et `Quot.sound`
apparaissent. Les 648 sources LSV contrôlées, hors commentaires et chaînes,
ne contiennent aucun `sorry`, `admit`, `axiom`, `unsafe` ou `native_decide`.
Journaux : `/tmp/lsv-resolvent-full-build.log`,
`/tmp/lsv-resolvent-signatures.log`, `/tmp/lsv-resolvent-axioms.log`,
`/tmp/lsv-resolvent-source-audit.log`.

## Point 4 — densité borélienne commune et équation à chaque temps (2 novembre 2026)

**Progrès vérifié, point 4 toujours partiel.** Le théorème concret
`scalarCenteredLaw_exists_integrated_density_curve` déduit des seules données
originales une même courbe q, un représentant borélien p, une constante C et
une sous-suite commune. La trace initiale et la convergence uniforme en temps
contre chaque test continu borné sont conservées. Pour chaque t dans (0,T],
la mesure q(t) est p(t,x) dx, p(t,.) est intégrable de masse un et vérifie la
borne héritée des scores. Pour chaque test spatial lisse compact, son moment
vérifie l'identité intégrée de Fokker–Planck entre 0 et tout t de [0,T].

Chaîne de preuves :

- `ScalarDensityFromScore` transforme le premier moment absolu du score en
  borne ponctuelle sur le tore, puis en domination de la loi recentrée par
  un multiple de Lebesgue. La constante est uniforme en n, dans le paramètre
  de lissage initial et dans la probabilité initiale.
- `NarrowLimitDomination` passe cette domination à la limite étroite, puis
  déduit l'intégrabilité, la masse et la borne presque partout de la densité.
- `NarrowCurveMeasurableDensity` utilise le Radon–Nikodym des noyaux finis
  relativement à une gaussienne fixe, équivalente à Lebesgue. Le représentant
  est mesurable simultanément en temps et en espace ; il ne résulte pas d'un
  choix indépendant de densités pour chaque temps. Aucune densité à t=0
  n'est supposée.
- `ScalarWholeLineDensity` applique ces outils à la courbe déjà construite.
- `ContinuousWeakTimeEquation` identifie les représentants BV avec les
  moments continus et transforme la dérivée distributionnelle L1 en une
  identité intégrée, jusqu'aux deux extrémités de l'intervalle.
- `ScalarWholeLineIntegratedEquation` vérifie l'intégrabilité du générateur
  par sa borne et la masse des probabilités, puis applique le lemme précédent
  à cette même courbe. Aucun moment ou dérivée temporelle des coefficients
  n'intervient.

Les deux dérivées spatiales faibles de a et sa continuité spatiale presque
partout en temps restent celles de H1. Aucune solution, convergence ou
estimation nouvelle n'est fournie au théorème concret. Le résultat ne prouve
ni la stricte positivité de p ni l'unicité de la courbe ni sa représentation
par l'EDS cible ; ces obligations restent ouvertes dans les points 2 et 4.

Validation : six modules et quinze déclarations enregistrées ; compilation
générale réussie (4 546 tâches), 2 555 signatures vérifiées et 2 899 contrôles
d'axiomes. Seuls `propext`, `Classical.choice` et `Quot.sound` apparaissent.
Aucun marqueur de preuve admise dans les 642 sources contrôlées, hors
commentaires et chaînes. Journaux : `/tmp/lsv-density-time-full-build.log`,
`/tmp/lsv-density-time-signatures.log`, `/tmp/lsv-density-time-axioms.log`
et `/tmp/lsv-density-time-source-audit.log`.

## Étape précédente — courbe scalaire commune et équation sur R (2 novembre 2026)

**Sous-étapes fermées : extraction d'une même courbe limite, continuité étroite,
trace initiale et équation scalaire originale.** La tension précédemment
prouvée reste valable sans moment de la probabilité initiale.

- `ScalarSmoothTestSeparation` prouve que les tests lisses compacts séparent
  les probabilités, par approximation uniforme des tests continus compacts.
- `ScalarLawCompactnessTools` transporte l'équicontinuité des moments vers
  la topologie étroite sur un compact de probabilités. Les indices finitement
  nombreux qui précèdent les estimations uniformes sont traités par continuité.
- `ScalarGlobalCurveCompactness` applique Prokhorov puis Arzelà–Ascoli aux
  courbes effectives : une même sous-suite convient à tous les temps. Chaque
  test continu borné converge uniformément sur [0,T], et la valeur en zéro
  est la projection prix de la probabilité initiale.
- `ScalarCenteredWeakEquation` et `OriginalScalarCenteredEquation` tirent
  l'équation sur les tests compacts de l'équation périodique construite.
  L'égalité des dérivées après périodisation et le recentrage sont démontrés.
- `ScalarCoefficientAlmostEverywhereError` donne les erreurs spatiales
  locales uniformes tendant vers zéro à presque tout temps, depuis H1.
  Aucune continuité temporelle de a n'est ajoutée.
- `ScalarWeightedNarrowLimit` et `ScalarWeakEquationLimitTools` passent les
  intégrales pondérées à la limite : convergence étroite, contrôle spatial
  local, mesurabilité des intégrales par noyaux et convergence dominée en temps.
- `ScalarWholeLineLimitEquation` applique ces outils à la famille concrète.
  Le théorème `scalarCenteredLaw_exists_whole_line_weak_curve` construit la
  courbe et la sous-suite depuis les coefficients et la probabilité initiale.
  Il ne reçoit ni solution scalaire, ni compacité, ni équation limite en entrée.

La continuité spatiale presque partout en temps figurant dans les prémisses
est celle des représentants déjà choisis dans H1. Les dérivées D et DD sont
les deux dérivées faibles originales. Aucun moment initial n'est demandé,
et aucune dérivée de b ou de rho en x n'intervient.

Validation de ce raccordement : neuf modules, vingt-neuf déclarations.
Compilation générale réussie (4 502 tâches), contrôle des 2 540 signatures
répertoriées et audit de 2 884 déclarations : seuls `propext`, `Classical.choice`
et `Quot.sound`, sans `sorryAx`. Aucun `sorry`, `admit`, axiome ajouté,
`unsafe` ou `native_decide` dans les 636 sources LSV contrôlées, hors
commentaires et chaînes. Les journaux sont
`/tmp/lsv-scalar-global-full-build.log`,
`/tmp/lsv-scalar-global-signatures.log`,
`/tmp/lsv-scalar-global-axioms.log` et
`/tmp/lsv-scalar-global-source-audit.log`.

**Le point 4 reste partiel** : la courbe PDE obtenue doit encore être identifiée
à la loi de la diffusion scalaire du point 2. L'existence de cette diffusion,
son unicité et les propriétés de sa densité restent ouvertes dans Lean.
Aucune de ces conclusions n'est remplacée par une nouvelle définition de la cible.

## Point 4 — tension scalaire uniforme, sans moment initial (2 novembre 2026)

**Sous-étape fermée : les lois scalaires effectivement construites forment
une famille tendue sur R, uniformément en n et en t dans [0,T].**
Ce résultat ne suppose ni moment de la loi initiale, ni solution scalaire
cible, ni convergence aux temps positifs.

Contrôle ciblé renouvelé le 2 novembre 2026 : le module
`LSV.ScalarUniformTightness` compile (4 319 tâches). Un fichier de contrôle
indépendant réinstancie les trois conclusions avec une probabilité initiale
arbitraire et vérifie les axiomes de sept résultats de la chaîne, depuis la
convergence initiale jusqu'au supremum uniforme des queues. Seuls `propext`,
`Classical.choice` et `Quot.sound` apparaissent. Aucune modification des
hypothèses ni de la preuve existante n'a été nécessaire.
Journaux : `/tmp/lsv-tightness-recheck-build.log` et
`/tmp/lsv-tightness-closure-audit.log` ; contrôle :
`/tmp/LSVTightnessClosureAudit.lean`.

Revalidation de clôture : les signatures finales et leur chaîne de dépendances
ont été relues, notamment la convergence des lois initiales et le traitement
des petits tores. La compilation complète réussit (4 502 tâches). Les trois
théorèmes finaux de tension n'utilisent que `propext`, `Classical.choice` et
`Quot.sound`. Les signatures et l'audit global ont été relancés ; aucun
marqueur de preuve admise n'apparaît dans les 638 sources contrôlées.
Journaux : `/tmp/lsv-tightness-final-full-build.log`,
`/tmp/lsv-tightness-final-signatures.log`,
`/tmp/lsv-tightness-final-axioms.log` et
`/tmp/lsv-tightness-final-source-audit.log`.

- `ScalarTightnessCutoff` construit les coupures chi_m, bornées entre zéro
  et un, égales à un sur [-m-1,m+1] et nulles au-delà de 2(m+1). Les bornes
  de leurs dérivées sont B1/(m+1) et B2/(m+1)^2, avec B1 et B2 démontrés
  et indépendants des lois. La convergence de leur intégrale vers un sous
  toute probabilité découle de la convergence dominée, sans moment.
- `ScalarUniformMassRetention` applique l'équation des q_n concrets :
  la variation de l'intégrale de chi_m jusqu'à T est au plus
  amax*T/2 * (B2/(m+1)^2 + B1/(m+1)). La convergence étroite des lois
  initiales puis le choix de m donnent une masse manquante arbitrairement
  petite, pour tous les temps et tous les indices assez grands.
- `ScalarUniformTightness` majore la queue par cette masse manquante. Les
  indices plus petits sont traités par le support des lois dans leurs
  cellules centrées, toutes contenues dans un même compact pour ces indices.
  `scalarCenteredLaw_uniform_tail` conclut pour tous les indices et tous les
  temps, y compris 0 et T. `scalarCenteredLaw_isTight` et
  `scalarCenteredLaw_uniform_tail_tendsto` donnent respectivement le prédicat
  standard de mathlib et la limite du supremum des queues.

Le rayon est choisi après la probabilité initiale, le paramètre de lissage
initial fixé et la tolérance. Il est uniforme en n et t ; aucune uniformité
sur l'ensemble de toutes les probabilités initiales n'est affirmée.
Les prémisses finales sont les valeurs et bornes originales des coefficients,
T > 0, le paramètre initial non négatif et une probabilité initiale quelconque.
Aucune dérivée ni hypothèse d'intégrabilité nouvelle n'est ajoutée.

Validation : trois modules et quinze déclarations nouvelles ; compilation
complète réussie (4 489 tâches), contrôle des signatures et audit de 2 855
déclarations. Seuls `propext`, `Classical.choice` et `Quot.sound` apparaissent,
sans `sorryAx`. Aucun marqueur de preuve admise dans les 627 sources LSV
contrôlées hors commentaires et chaînes. Les journaux de cette étape sont
`/tmp/lsv-tight-full-build.log`, `/tmp/lsv-tight-signatures.log` et
`/tmp/lsv-tight-axioms.log`.

Depuis ce checkpoint de tension, l'extraction et l'équation limite ont aussi
été fermées (voir le checkpoint précédent). L'identification avec la diffusion
cible du point 2 reste ouverte. La tension des lois à chaque temps n'est pas
la tension de lois sur un espace de trajectoires. Le programme global n'est pas fermé.

## Points 4 et 7 — limite non linéaire pour le q_n construit (2 novembre 2026)

**Premier raccordement fermé : la construction non linéaire sur chaque tore
utilise désormais le q_n effectivement construit. Le second raccordement,
vers la cible scalaire sur R, reste partiel.**

Les modules de `LSV/Classical/` adaptent les preuves existantes à l'interface
classique. Ils réutilisent les outils génériques et le solveur fini déjà
vérifiés ; ils ne postulent ni compacité, ni solution, ni flux limite.

- `Compatibility` expose les jets spatiaux et la continuité du q_n construit,
  sans déclarer de régularité C∞ jointe en temps et espace.
- `ScalarMomentTimeControl` démontre le contrôle temporel depuis l'équation
  des jets sur [0,T], y compris aux extrémités. C'est le remplacement effectif
  du recours antérieur à une dérivée temporelle globale.
- La suite de preuves porte les estimations finies, la compacité forte L1,
  l'extraction commune, la marginale exacte, puis les flux prix, mixte, dérive
  et diffusion. Les moments continus construisent ensuite la courbe de
  probabilités ; sa mesure d'occupation est identifiée à la même densité.
- `OriginalProfile` déduit la régularité jointe des coefficients approchés de
  leurs convolutions. La variance garde sa dépendance en x ; aucune dérivée
  de rho en x ni de b dans les données originales n'est demandée.
- `OriginalPeriodicExistence.original_periodic_calibrated_law` fournit la
  solution périodique et son équation faible depuis les seules valeurs et
  bornes originales, l'indice, le paramètre de mollification initiale et la
  probabilité initiale. Les hypothèses originales de dérivées n'interviennent
  que dans les estimations extérieures, encore à raccorder.
- `CenteredLawIdentification` identifie la marginale à la loi scalaire
  construite, puis après recentrage à `scalarCenteredLaw`, à chaque temps.
  La trace jointe recentrée est exactement `initialCenteredLaw`. Les coutures
  sont traitées par les inverses boréliens presque partout sous les densités,
  sans supposer que ces inverses discontinus seraient continus.
- `ScalarCompactTestTimeControl` périodise réellement les tests compacts et
  prouve leur accord local avec leurs dérivées. Il en déduit
  `scalarCenteredLaw_compact_test_uniform_modulus` : pour chaque test,
  un C et un seuil d'indice indépendants de la loi initiale contrôlent
  l'écart des moments par C|t-s|. Cette estimation ne constitue pas encore
  une preuve de tension ou de convergence des lois.

L'ancienne construction auxiliaire à marginale constante reste utilisée
pour construire le scalaire. Elle ne dépend pas de la nouvelle existence
non linéaire : le graphe d'importations est acyclique.

Validation de cette étape : compilation complète réussie (4 485 tâches),
signatures contrôlées et audit des 2 840 déclarations enregistrées. Les 334
nouvelles déclarations ne dépendent que des axiomes usuels `propext`,
`Classical.choice` et `Quot.sound`, sans `sorryAx`. La vérification des
sources ne trouve aucun marqueur de preuve admise. Les 88 modules sont
accessibles depuis `LSV.lean`. Voir le README pour les journaux.
Les anciennes entrées ci-dessous sont des checkpoints historiques ; le
programme de référence en tête de document donne l'état actuel.

## Point 4 — raccordement discret concret et lois recentrées (1er novembre 2026)

**Sous-étape fermée : le solveur non linéaire fini accepte maintenant le q_n
construit, sans supposer d'extension lisse en temps. Le raccordement global
à la cible sur R et le portage de la limite non linéaire restent ouverts.**

Neuf modules ajoutent 49 déclarations vérifiées (836 lignes) :

- `ClassicalScalarTimeAveraging` démontre la différentiation spatiale sous
  l'intégrale temporelle à partir des jets continus, la régularité de tous
  les ordres de l'intégrale et l'équation discrète exacte par FTC.
- `ClassicalScalarNonlinearGrid` définit l'interface classique et construit
  `PeriodicScalarGrid`. Les théorèmes d'existence et d'entropie du solveur
  existant s'appliquent directement, sans nouvelle hypothèse de solution.
- `OriginalNonlinearScalarGrid` produit cette interface depuis les coefficients
  originaux et la loi initiale gaussiennement mollifiée. La variance peut
  toujours dépendre de x ; aucune dérivée de rho en x ou de b n'est demandée.
- `ClassicalScalarGridBounds`, `ClassicalScalarGridDerivatives` et
  `ClassicalScalarGridSources` fournissent ellipticité, cohérence O(tau),
  bornes C2 et contrôle de la source prix, uniformes en la discrétisation.
  Leurs constantes restent propres au tore fixé ; elles ne doivent pas
  être confondues avec les budgets extérieurs uniformes en n.
- `OriginalNonlinearGridScores` identifie le score des états non linéaires
  à la dérivée logarithmique du même q_n. Son énoncé final choisit C avant
  n, la loi initiale, le maillage, le degré de Fourier et la pénalisation.
  Les seules hypothèses de dérivées sont les deux dérivées faibles de a
  du livre, avec leur borne commune.
- `ClassicalScalarLaw` construit les probabilités sur la cellule puis sur
  la droite recentrée, les identifie à la loi du cercle et transfère
  l'équation faible ainsi que le contrôle temporel testé à la même densité.
- `OriginalScalarCenteredLaw` démontre la continuité étroite des lois
  recentrées, l'égalité de leur loi initiale à la projection prix de la
  loi initiale jointe concrète, puis sa convergence vers la marginale de
  la loi originale. Aucun moment supplémentaire de la loi initiale n'est
  demandé pour cette convergence à t=0.

Contrôle des dépendances : la construction scalaire reste celle de l'auxiliaire
à marginale constante ; le nouveau solveur fini ne sert pas à démontrer sa
propre entrée. Il n'y a donc pas de boucle entre cette entrée et les nouveaux
systèmes. L'existence de la cible sur R n'a été ni postulée ni introduite
comme champ d'une structure censée la construire.

Compilation complète : 4 397 tâches réussies. Les signatures et dépendances
axiomatiques des 2 506 déclarations enregistrées sont contrôlées dans
`Inspect.lean` et `Verify.lean`. Seuls `propext`, `Classical.choice` et
`Quot.sound` apparaissent ; aucun `sorryAx`. Le contrôle des sources, après
retrait des commentaires imbriqués et des chaînes, ne trouve aucun `sorry`,
`admit`, `axiom`, `opaque`, `unsafe` ou `native_decide`.
Journaux : `/tmp/lsv-scalar-bridges-full-build.log`,
`/tmp/lsv-scalar-bridges-signatures.log`, `/tmp/lsv-scalar-bridges-axioms.log`.

## Point 4 — densités classiques positives et scores effectifs (1er novembre 2026)

**Sous-étape fermée : construire les q_n et leurs scores depuis les données
originales. Le point 4 entier reste partiel pour les deux raccordements
précisés ci-dessus.**

Chaîne vérifiée :

- `ScalarContinuousLawIdentification` identifie la limite uniforme avec la
  loi contre tous les tests continus du cercle, à chaque temps.
- `DensityMapIdentification` et `ScalarBorelInverse` identifient les densités
  par l'inverse borélien presque partout de la projection sur le cercle.
  `ScalarContinuousDensityIdentification` en déduit l'égalité avec la même
  densité d'occupation ; `ScalarContinuousInitialTrace` identifie la donnée
  initiale point par point, y compris aux bords.
- `ScalarPeriodicJetExtension` prouve le raccordement spatial de tous les
  jets par convergence uniforme sur la droite. Aucune continuité du
  représentant borélien du cercle n'est supposée.
- Les trois modules `ScalarClassicalProductJet`,
  `ScalarClassicalFluxIdentification` et `ScalarClassicalTimeEquation`
  identifient les flux différentiés à ceux de a q, puis la dérivée en temps.
  `ScalarClassicalEndpointEquation` fournit l'équation intégrée et les
  dérivées unilatérales aux temps 0 et T.
- `ScalarMinimumCalculus`, `ScalarParabolicMinimum` et
  `ScalarStrictPositivity` prouvent le principe du minimum périodique et
  la positivité stricte. Une borne inférieure exponentielle est construite
  pour chaque tore ; elle n'est pas utilisée dans la constante des scores.
- `ScalarConstructedClassicalDensity` sélectionne un seul objet portant
  toutes ces propriétés, sans solution ni estimation supplémentaire en
  entrée. `OriginalScalarClassicalFamily` l'applique aux approximations et
  aux données initiales gaussiennes concrètes.
- `ClassicalScalarScoreEvolution` différentie les moments de score en
  utilisant les jets temporels construits et un intervalle strictement
  intérieur pour la règle de Leibniz. `ClassicalScalarScoreBudgets` réutilise
  l'énergie spatiale, la comparaison de Riccati et l'interpolation ; la
  continuité donne aussi l'estimation au temps terminal.
- `OriginalConstructedScalarScores.scalarClassicalDensity_uniform_scores`
  fournit le budget de tous les ordres réels p>0 avec un même C_p pour tous
  les n, rayons initiaux et lois initiales. Ses prémisses ne contiennent ni
  courbe scalaire, ni convergence, ni hypothèse de score.

Contrôle des dépendances : l'existence faible scalaire utilisée au départ
provient du modèle auxiliaire à marginale prix identiquement égale à 1,
construite explicitement. Elle ne suppose pas l'existence des q_n cherchés.
Les estimations nouvelles n'utilisent aucune dérivée supplémentaire de a
pour leur constante uniforme, ni de dérivée en x de rho ou de dérivée de b.

Validation : 20 modules, 1 679 lignes nouvelles, 75 déclarations ajoutées aux
contrôles. Compilation complète réussie (4 388 tâches), signatures vérifiées,
audit des 2 457 déclarations avec seulement `propext`, `Classical.choice` et
`Quot.sound`, sans `sorryAx`. Ces contrôles certifient les énoncés formalisés ;
ils ne ferment pas les raccordements encore ouverts.

## Point 4 — compacité uniforme commune et limites continues (31 octobre 2026)

**Sous-étape fermée : les régularisations effectives ont une même sous-suite
uniformément convergente, sur le cylindre fermé, à tous les ordres spatiaux.**
Ce résultat ne ferme pas le point 4 entier.

- `ScalarIntervalEmbedding`, `ScalarRectangleEmbedding` et `ScalarQuadraticTrace`
  prouvent les contrôles ponctuels et de traces depuis les intégrales. Les
  dérivées temporelles ne sont demandées qu’à l’intérieur de l’intervalle ;
  la continuité fournit les valeurs aux extrémités.
- `ScalarSmoothedJetBudgets` applique la contraction quadratique aux
  convolutions des véritables dérivées faibles de q et du flux aq.
  `ScalarSmoothedPointBounds` en déduit des bornes ponctuelles à tout ordre.
  Aucune norme de dérivée du noyau de lissage ne figure dans les constantes.
- `ScalarSmoothedModulus` donne un contrôle Lipschitz spatial et un contrôle
  temporel de type Hölder 1/2, uniformes en rayon de lissage, y compris en
  t=0 et t=T.
- `ScalarSmoothedCompactness` applique Arzelà–Ascoli puis la compacité du
  produit dénombrable : **une seule sous-suite** fonctionne pour tous les
  ordres, sans supposer cette extraction.
- `ScalarContinuousJetLimit` établit les véritables relations de dérivation
  spatiale des fonctions limites dans la cellule ouverte. Le prolongement
  par projection utilisé pour les écrire sur R² est seulement continu ;
  aucune extension lisse à travers le bord temporel n’est revendiquée.
- `ScalarUniformLimitProperties` conserve les valeurs périodiques aux deux
  bords spatiaux à chaque ordre, ainsi que la non-négativité et la masse un
  de la limite d’ordre zéro **à chaque temps**.
- `OriginalScalarContinuousJetFamily.scalarRegularizations_continuous_jet`
  assemble ces conclusions depuis les coefficients originaux et la loi
  initiale, sans entrée supplémentaire portant sur une solution scalaire.

Les constantes sont uniformes en rayon de lissage sur **un tore fixé** ;
elles peuvent dépendre de l’indice extérieur n et de l’ordre. Il ne s’agit
pas encore des estimations de score uniformes en n.

Restent, pour ce raccordement : identifier les limites à la même densité
faible et à sa donnée initiale, obtenir l’équation temporelle classique,
justifier le raccordement périodique lisse et traiter l’interface de
régularité aux bords temporels, puis prouver la stricte positivité. Les
valeurs périodiques compatibles ne constituent pas à elles seules une
preuve formelle de ce raccordement. L’assemblage en SmoothPeriodicScalarCurve,
les scores uniformes effectifs et l’identification de la cible sont toujours
ouverts. Aucun axiome d’existence scalaire ni hypothèse de régularité de la
solution n’a été ajouté.

Validation de cette étape : dix modules nouveaux, 870 lignes et 49
déclarations enregistrées. Compilation complète réussie (4 367 tâches),
contrôle des signatures réussi et audit de 2 382 déclarations : une sans
axiome, les autres ne dépendant que de `propext`, `Classical.choice` et
`Quot.sound`. Aucun `sorryAx`. Aucun `sorry`, `admit`, `axiom` ou `opaque`
n’est présent dans les sources du projet hors commentaires.
Journaux de contrôle :
`/tmp/lsv-scalar-continuous-jet-full-build.log`,
`/tmp/lsv-scalar-continuous-jet-signatures.log` et
`/tmp/lsv-scalar-continuous-jet-axioms.log`.

## Point 4 — montée en régularité faible à tout ordre fermée (31 octobre 2026)

**Sous-étape fermée : toutes les dérivées faibles mixtes d’ordre fini de la
même densité scalaire construite sont dans L2 sur chaque cylindre fixé.
Le point 4 entier reste partiel.** Neuf modules nouveaux, 949 lignes,
63 déclarations supplémentaires enregistrées dans les contrôles.

1. `ScalarWeakJets` formalise une chaîne finie de véritables dérivées faibles.
   La règle de Leibniz sépare le produit D^k(aq) en a D^k q et un reste.
   La dérivée de ce reste ne nécessite que les dérivées de q jusqu’à k :
   l’estimation de l’ordre k+1 ne suppose donc pas cet ordre déjà construit.
2. `ScalarIteratedSmoothing` identifie les convolutions itérées de la même
   densité et du même flux. Les dérivées du noyau initial sont transférées
   sur la donnée initiale lisse ; le passage à la limite est testé à tout ordre.
3. `ScalarJetEnergy` contrôle le commutateur et les sources à l’ordre k,
   puis l’énergie de la dérivée k+1 des régularisées, indépendamment du
   rayon de lissage. `ScalarConstructedAllOrders` retire le lissage dans le
   dual quadratique et construit une suite cohérente f_k = D_x^k q.
   Une extension conserve toutes les dérivées précédentes.
4. `ScalarAllOrdersParabolic` établit, pour chaque k,

       ∂t f_k = [D_x^(k+2)(a q) + D_x^(k+1)(a q)] / 2.

   Le membre de droite est identifié en dérivées faibles et appartient à L2.
   La commutation temps/espace est démontrée sur les tests généraux, avec
   vérification de leurs conditions aux extrémités temporelles.
5. `ScalarWeakTimeProduct` démontre la règle de produit temporelle faible.
   `ScalarDifferentialSpan` montre que les combinaisons finies des f_k à
   coefficients lisses périodiques restent dans L2 et possèdent des dérivées
   faibles en temps et en espace dans cette même classe. Cette fermeture
   utilise la douceur des coefficients **déjà lissés**, sans nouvelle
   hypothèse de dérivée temporelle sur les coefficients originaux.
6. `ScalarAllMixedOrders` construit une famille indexée par les mots finis
   en « temps » et « espace ». Le mot vide donne exactement la densité q,
   et ajouter une lettre donne sa dérivée faible correspondante. Cette
   formulation garde une même densité de départ et toutes les identités.
   Elle n’affirme pas l’égalité point par point de versions choisies pour
   deux mots représentant le même multi-indice.
7. `OriginalScalarAllOrdersFamily.scalarDensity_all_mixed_orders` raccorde
   la construction à chaque q_n effectif. Ses seuls arguments sont les
   coefficients originaux, T>0, l’indice n, lam>=0 et la loi initiale.
   Ni solution, ni régularité, ni convergence supplémentaire n’est fournie.

Portée précise : les constantes peuvent dépendre de n et de l’ordre des
dérivées. Ce résultat ne fournit pas encore le représentant classique avec
la bonne donnée initiale, sa stricte positivité ou les scores uniformes.
Ces obligations ne sont ni supposées ni déclarées closes par ce bloc.

Compilation complète : 4 356 tâches. Contrôle des signatures réussi ;
2 333 déclarations auditées dans `Verify.lean`, uniquement `propext`,
`Classical.choice` et `Quot.sound`. Aucun `sorryAx`, aucun axiome
mathématique ajouté. Journaux :
`/tmp/lsv-scalar-all-orders-full-build.log`,
`/tmp/lsv-scalar-all-orders-signatures.log`,
`/tmp/lsv-scalar-all-orders-axioms.log`.

## Point 4 — étape précédente : régularité parabolique H2 (30 octobre 2026)

**Sous-étape fermée : deux dérivées spatiales et une dérivée temporelle dans
L2 pour la même densité scalaire réellement construite. Le point 4 complet
reste partiel.** Onze modules ajoutent 44 théorèmes et 9 définitions.

1. `ScalarWeakConvolution` déduit la commutation dérivée/convolution des
   identités faibles. Le passage à un ensemble de temps où l’identité vaut
   pour tous les points spatiaux utilise les rationnels puis la continuité.
2. `ScalarVariationalEquation` établit q_t = ∂x J avec
   J = (a Q + a_x q + a q)/2, Q = ∂x q, et conserve le terme initial.
   Le courant J dans L2 est une conséquence de la construction H1.
3. `ScalarDerivativeSmoothing` identifie le défaut après une dérivation.
   Il utilise seulement q et Q déjà construits, sans supposer ∂xx q.
   `ScalarDifferentiatedErrorBudget` borne son carré intégré indépendamment
   du rayon de lissage sur le tore fixé.
4. `ScalarSecondEnergy` transfère la dérivée du noyau sur la donnée initiale
   lisse r, puis prouve la borne de ∂xx q_δ. `ScalarConstructedH2` retire
   le lissage dans le dual et construit R = ∂x Q dans L2.
5. `ScalarCompactFluxRecovery` contrôle le commutateur compact en L1 et
   prouve la convergence testée du véritable flux convolué. Avec l’identité
   de `ScalarSmoothedTimeTests`, cela fournit l’équation pour des tests
   généraux φ(t,x), sans supposer une approximation par tests séparables.
6. `ScalarConstructedTimeDerivative` identifie la dérivée faible temporelle :

       ∂t q = [a R + (2 a_x + a) Q + (a_xx + a_x) q] / 2.

   Ce membre de droite appartient effectivement à L2. La définition
   `HasScalarPeriodicWeakTimeDerivative` autorise tous les tests lisses
   périodiques en espace nuls à t=0 et t=T, et donc les tests à support
   compact dans l’intervalle temporel ouvert.
7. `OriginalScalarH2Family.scalarDensity_parabolic_H2` applique l’ensemble
   à chaque famille originale concrète. Les données d’entrée sont inchangées.
   Les dérivées lisses des coefficients approchés sont construites, et ne
   constituent pas de nouvelles hypothèses sur les coefficients originaux.

Les constantes de ce bloc ne sont pas annoncées uniformes sur les tores
croissants. Aucun représentant classique strictement positif n’est encore
construit. Les scores uniformes restent prouvés pour une courbe classique
compatible, sans application à la courbe faible avant ce raccordement.

Validation : compilation complète, 4 347 tâches ; signatures vérifiées ;
2 270 déclarations auditées, uniquement `propext`, `Classical.choice`,
`Quot.sound`. Aucun `sorryAx`, aucune hypothèse de régularité de la densité
dans le théorème d’application aux coefficients originaux. Les seuls
arguments de celui-ci sont les données originales, T>0, n, le paramètre
initial lam>=0 et la loi initiale. Journaux :
`/tmp/lsv-scalar-h2-full-build.log`,
`/tmp/lsv-scalar-h2-signatures.log`,
`/tmp/lsv-scalar-h2-axioms.log`.

## Point 4 — étape précédente : énergie parabolique et régularité H1 effectives (30 octobre 2026)

**Sous-étape fermée : la même densité scalaire q_n et son flux a_n q_n
appartiennent à L2_t H1_x sur chaque tore fixé. Le point 4 complet reste
partiel.** Dix-sept modules ajoutent 69 théorèmes et 6 définitions, sans
ajouter de champ supposant une solution régulière ou une estimation sur q_n.

1. `ScalarWeakSquareBudget` passe le budget quadratique de la famille finie
   à sa limite forte L1, puis à sa marginale scalaire par Jensen. Il fournit
   effectivement q_n dans L2, sans supposer sa régularité classique.
2. `ScalarSmoothedEnergy` démontre les intégrations par parties et l’identité
   d’énergie de la densité régularisée. Le défaut de premier ordre

       E_δ = ∂x A_δ - a ∂x q_δ + A_δ

   est conservé dans l’estimation. La seule borne L1 du commutateur d’ordre
   zéro de l’étape précédente ne suffirait pas.
3. Les noyaux compacts périodisés sont construits dans `ScalarCompactKernel`.
   `ScalarCompactDerivativeBudget` contrôle leur moment dérivé indépendamment
   de δ. `IntegralKernelSquare` et `ScalarKernelCommutatorSquare` démontrent
   l’estimation L2 du véritable noyau du défaut, par ses bornes intégrales
   en chaque variable. Aucun gradient de q n’y est supposé.
4. `ScalarWeightedOccupation` identifie A_δ comme convolution de a q, même
   pour a dépendant du temps. Le passage aux sections presque partout utilise
   l’égalité des mesures d’occupation et Fubini, pas une intersection non
   dénombrable d’ensembles de mesure pleine.
5. `ScalarPrimitiveParabolicBudgets` déduit les constantes sur le tore fixé
   des seules données lisses positives périodiques. `ScalarUniformParabolicEnergy`
   prouve l’estimation depuis la donnée initiale réelle, avec des constantes
   indépendantes de δ :

       ∫ q_δ(t,x)^2 dx + (m/2) ∫_0^t ∫ |∂x q_δ|^2 ≤ C.

6. `ScalarCompactTestRecovery` et `ScalarCompactOccupationRecovery` retirent
   le lissage contre tous les tests lisses périodiques en espace et dépendant
   du temps. La limite est la densité d’occupation déjà sélectionnée, sans
   extraction vers une autre loi ni hypothèse de convergence ajoutée.
7. `ScalarConstructedH1.weakDensity_unweighted_dual_budget` passe à la limite
   dans le dual quadratique. `weakDensity_H1_regular` en déduit une dérivée
   faible Q dans L2 pour la même q. `ScalarH1Flux.weakDensity_and_flux_H1`
   justifie la règle de produit ∂x(aq)=aQ+(∂x a)q et son intégrabilité L2.
8. `OriginalScalarH1Family.scalarDensity_H1` applique le résultat à chaque
   approximation issue des coefficients et de la loi initiale originaux.
   Il ne demande au lecteur de fournir ni q_n, ni score, ni borne inférieure
   de q_n, ni convergence de dérivées.

**Portée exacte des constantes :** uniformité par rapport au rayon δ sur
un tore et pour un indice n fixés. Les constantes peuvent dépendre de n et
de la densité initiale lissée. Les budgets de score indépendants de n ne sont
donc pas encore obtenus pour cette famille effective. Aucune hypothèse
nouvelle sur les coefficients originaux, la dépendance de v en x ou les
dérivées de b et rho n’est introduite.

**Suite indispensable :** régularité parabolique d’ordre supérieur et
représentant classique, stricte positivité, assemblage de
`SmoothPeriodicScalarCurve`, application des estimations de score déjà
prouvées pour ce type, puis identification de la limite avec la cible
scalaire. Une borne H1 ne ferme pas ces obligations. Le point 2 reste ouvert
sur la construction de l’EDS scalaire ; les autres points ne changent pas
de statut.

**Contrôles réussis pour ce bloc :** compilation complète (4 336 tâches),
inspection des signatures et audit des 2 217 déclarations enregistrées.
Les dix-sept nouveaux modules ne contiennent aucun `sorry`, `admit`, axiome
ajouté, `unsafe` ou `native_decide`. L’audit ne relève que `propext`,
`Classical.choice` et `Quot.sound`, y compris pour `weakDensity_H1_regular`
et l’application `scalarDensity_H1`. Journaux :
`/tmp/lsv-scalar-h1-full-build.log`,
`/tmp/lsv-scalar-h1-signatures.log` et
`/tmp/lsv-scalar-h1-axioms.log`.

## Étape précédente du point 4 — régularisation de la même loi scalaire (30 octobre 2026)

**Sous-étape fermée ; le point 4 complet reste partiel.** Six modules ajoutent
47 théorèmes publics, 14 définitions et une structure de noyaux lisses.
Ils n’ajoutent aucun champ supposant une solution scalaire classique.

- `ScalarPeriodicSmoothing` construit la convolution contre une probabilité
  sur le cercle. La dérivation sous l’intégrale à tout ordre, la périodicité,
  la masse et la positivité des régularisées gaussiennes sont démontrées.
  Les bornes de noyaux viennent de la périodicité et de la compacité.
- `ScalarClassicalMoments` démontre la continuité du couplage entre une loi
  étroitement continue et un test variant continûment en norme uniforme.
  Il en déduit, pour la loi scalaire déjà construite, la continuité du
  générateur testé et la dérivation classique des moments sur (0,T).
- `ScalarSmoothedEquation` utilise cette même loi pour construire q_ε et
  A_ε, respectivement les convolutions de la loi et de sa pondération par a.
  Ces fonctions sont conjointement continues et lisses en espace. L’équation
  exacte et l’évolution depuis la donnée initiale sont démontrées :

      ∂t q_ε = (∂x² + ∂x) A_ε / 2,
      A_ε = a q_ε + R_ε.

  Le terme R_ε n’est pas supprimé. L’identité d’occupation contre le noyau
  est obtenue pour chaque x, sans prétendre disposer d’un ensemble exceptionnel
  commun par réunion non dénombrable.
- `ScalarGaussianRecovery` identifie les intégrales testées à l’ajout d’un
  bruit gaussien sur le cercle. La convergence vers la **même loi** est prouvée
  contre tout test continu, à chaque temps fixé, y compris zéro. Cette étape
  ne prouve pas encore la convergence L1 des régularisées vers q.
- `ScalarGaussianCommutator` prouve, pour une probabilité quelconque et un
  coefficient périodique B-lipschitzien,

      ∫ |R_ε(x)| dx ≤ B √ε E|G|,    G ~ N(0,1).

  Le déroulement du noyau périodisé, Fubini et la domination sont justifiés.
  Cette estimation ne requiert ni densité, ni score, ni minimum de densité.
- `OriginalScalarRegularization` applique la construction à chaque q_n déjà
  sélectionnée. Les bornes des dérivées faibles originales de a fournissent
  une constante C commune telle que ∫|R_{n,ε}| ≤ C√ε. Son quantificateur
  précède n, le temps, la loi initiale et ε. Aucune troisième dérivée uniforme,
  dérivée temporelle originale ou hypothèse nouvelle sur b, rho ou v n’est ajoutée.

Ici ε désigne la **variance du lissage spatial gaussien**, pas le paramètre de
régularisation du dénominateur du modèle LSV.

**Obligations restantes :** une famille lisse et positive qui converge
étroitement ne suffit pas à prouver que sa limite est lisse et strictement
positive. La borne L1 de R_ε ne contrôle pas ses dérivées. Il reste à établir
les estimations paraboliques nécessaires pour q_n, puis sa stricte positivité
et son assemblage dans `SmoothPeriodicScalarCurve`. Les scores uniformes
antérieurs restent donc conditionnels à cette étape. Aucun des quinze points
n’est artificiellement promu au statut « fermé » par ce complément.

Contrôles réussis : compilation complète (4 319 tâches), vérification des
signatures et audit des 2 142 déclarations de `Verify.lean`. Les six nouveaux
modules ne contiennent aucun `sorry`, `admit`, axiome ajouté, `unsafe` ou
`native_decide`. Les dépendances axiomatiques de l’ensemble audité sont
uniquement `propext`, `Classical.choice` et `Quot.sound`. Journaux :
`/tmp/lsv-scalar-regularization-full-build.log`,
`/tmp/lsv-scalar-regularization-signatures.log` et
`/tmp/lsv-scalar-regularization-axioms.log`.

## Point 4 — densité scalaire effective et raccordement faible (30 octobre 2026)

Huit modules, 50 théorèmes et 21 définitions supplémentaires ferment des
sous-étapes du point 4. **Le point 4 complet reste partiel**, et le point 2
ne change pas de statut. Il ne s’agit pas d’une preuve de l’EDS scalaire.

- `LastCoordinateMarginal` établit la réassociation des mesures, Fubini,
  l’intégrabilité, la positivité presque partout et la contraction L1 lors
  de l’intégration de la coordonnée auxiliaire. Ces lemmes sont réutilisables.
- `ScalarConstructedOccupation` fixe une seule famille finie et une seule
  limite déjà construites depuis les données primitives. Il en déduit la
  loi scalaire et sa densité q, la convergence forte des marginales sur cette
  même sous-suite, la masse un presque partout en temps et l’occupation.
- `ScalarOccupationMeasure` prouve l’égalité des mesures d’occupation, puis
  le transfert des tests boréliens et l’équivalence des intégrabilités.
  Aucune réunion non dénombrable d’ensembles exceptionnels n’est utilisée.
- `ScalarPeriodicWeakDerivative` construit la dérivée faible Q de q à partir
  du dual de Fisher des approximations effectives. Il prouve ∫Q²/q < ∞,
  avec Q=0 lorsque q=0. Tous les tests lisses périodiques en espace et lisses
  en temps sont inclus ; q n’est pas supposée différentiable.
- `ScalarConstructedEvolution` donne l’évolution exacte des moments jusqu’aux
  deux extrémités, leur absolue continuité et leur module temporel :

      |∫h dν_t − ∫h dν_s| ≤ (a_max/2)(C₂+C₁)|t−s|,

  où C₁ et C₂ bornent les deux dérivées du test en coordonnées physiques.
  La constante affichée ne contient ni le score, ni un minimum de q,
  ni une norme de la donnée initiale.
- `ScalarDensityWeakEquation` démontre directement, pour la densité obtenue,
  q_t = (∂²+∂)(a q)/2 au sens faible et la donnée initiale r. Le signe de
  la dérive est vérifié par la fermeture du générateur a(∂²−∂)/2.
- `ScalarWeakProduct` démontre la règle de produit faible, puis identifie
  ∂y(aq)=aQ+(∂y a)q pour cette même densité. Aucun produit de distributions
  ni dérivée classique de q n’est supposé.
- `OriginalScalarWeakFamily` applique les résultats aux coefficients lissés
  et périodisés et à la marginale gaussienne initiale déjà construits. Il
  fournit les fonctions concrètes `scalarLaw` et `scalarDensity`, leur
  équation et leur trace, leurs dérivées faibles et le module temporel
  uniforme à partir de la borne originale a_max.

**Limite essentielle :** la borne de Fisher obtenue dans ce bloc est finie
sur chaque tore fixé, mais sa constante peut dépendre de n et de la donnée
initiale lissée. Elle n’est pas l’estimation de score uniforme à temps positif.
Il faut encore démontrer la régularité parabolique classique et la stricte
positivité de la solution faible avant d’utiliser les théorèmes de score
antérieurs et de produire `SmoothPeriodicScalarCurve`. Ces propriétés n’ont
été ajoutées à aucune hypothèse du résultat de construction.

Contrôles réussis : compilation complète (4 313 tâches), vérification des
signatures et audit des 2 080 déclarations de `Verify.lean`. Aucun `sorry`,
`admit`, axiome ajouté ou contournement de vérification dans les nouveaux
modules. Les dépendances axiomatiques observées sont uniquement `propext`,
`Classical.choice` et `Quot.sound`. Les journaux de ce bloc sont
`/tmp/lsv-scalar-weak-closure-full-build.log`,
`/tmp/lsv-scalar-weak-closure-signatures.log` et
`/tmp/lsv-scalar-weak-closure-axioms.log`.

## Points 2 et 4 — évolution temporelle et scores uniformes vérifiés

Treize modules ajoutent 48 théorèmes, 15 définitions et une structure de
données primitives. Ils construisent la solution scalaire faible périodique,
mais pas encore sa version classique ni la diffusion cible sur R.

### Point 4 : construction effective d’une courbe scalaire faible

`ScalarWeakConstruction` place le générateur recherché dans la coordonnée
facteur : b = -a/2 et eta = sqrt(a). La coordonnée prix auxiliaire a pour
coefficient et marginale les fonctions constantes 1, sur une période de longueur
1. La donnée initiale jointe est r(y), avec ∫r=1. La courbe auxiliaire est donc
entièrement explicite ; l’existence de la solution scalaire recherchée n’y est
pas supposée. Le théorème faible sur le tore déjà vérifié peut alors être
appliqué, et son équation du facteur donne le générateur a(∂²-∂)/2.

`OriginalScalarWeakInput` construit toutes ces données depuis les coefficients
approchés et la marginale initiale gaussienne déjà construits. Le théorème
`exists_original_weak_scalar_curve` produit une courbe de probabilités continue,
son équation faible avec tous les tests prévus et la formule explicite de sa
loi initiale. Aucune indépendance de la loi initiale originale n’est demandée.

Cette courbe faible n’est pas encore la courbe classique `SmoothPeriodicScalarCurve`
requise par la construction LSV avec marginale prescrite. Sa densité lisse et
strictement positive doit encore être établie. Les scores ci-dessous ne sont
donc pas encore appliqués à la solution faible obtenue.

### Point 4 : les scores sont maintenant des conclusions

- `LocalCompactLeibniz` justifie la dérivation sous l’intégrale avec une
  domination obtenue sur un cylindre compact. La positivité de q est requise
  seulement sur [0,T], comme dans `SmoothPeriodicScalarCurve`.
- `ScalarScoreTimeDerivative` calcule la variation du score par la règle du
  quotient, démontre la commutation des dérivées mixtes et identifie la
  variation temporelle à l’expression spatiale déjà étudiée.
- `ScalarCurveScoreEvolution` applique effectivement l’équation scalaire :
  le taux R_p est désormais I_p’, pour tous les moments pairs. Les bornes
  ne supposent aucun contrôle uniforme de la troisième dérivée de a.
- `RiccatiUniformEntry` et `ScoreMomentLadder` démontrent l’entrée depuis un
  score initial arbitraire. Une induction utilisant les moments précédents
  sur un intervalle court donne I_(2n)(t) ≤ A_n(1+1/t)^n. Les A_n sont
  explicites et ne dépendent ni de T ni de la période ni de la densité initiale.
- `ScalarScoreUniformSecondMoment`, `ScalarScoreUniformEvenMoments` et
  `ScalarScoreAllMoments` prolongent ces bornes jusqu’à t=T, puis interpolent
  avec la mesure de probabilité q dx. On obtient pour chaque p>0 :

      ∫ q(t,x) |∂x q(t,x)/q(t,x)|^p dx ≤ C_p (1 + (1/t)^(p/2)).

  Le quantificateur existentiel de C_p précède celui de la courbe scalaire.
  Aucun minimum de q ni norme du score initial ne figure dans cette constante.
- `OriginalScalarScoreBudget` déduit une constante commune des bornes sur
  les dérivées faibles originales. Le résultat s’applique aux coefficients
  construits et à leurs translations spatiales, dont le passage du rectangle
  centré au rectangle d’intégration. Il demande encore une courbe g compatible ;
  il ne produit pas g et ne doit pas être lu comme un théorème d’existence.

### Point 2 : coefficients de l’EDS et stabilité déterministe

- `ScalarCoefficientStability` prouve le facteur exact
  |sqrt(u)-sqrt(v)| ≤ |u-v|/(2 sqrt(a_min)), ainsi que les bornes quadratiques
  séparées de la dérive et de la diffusion. Pour l’approximation concrète,
  l’erreur e_n est mesurable et ∫ e_n² dt → 0 sur chaque compact spatial.
- `OriginalScalarLipschitz` déduit les représentants spatialement lipschitziens
  par convergence des approximations et continuité des représentants originaux.
  La propriété vaut hors d’un seul ensemble nul de temps, pour toutes les
  positions. Le temps reste seulement mesurable. Les constantes de la dérive
  et de la diffusion sont respectivement C/2 et C/(2 sqrt(a_min)).

Ces résultats ne sont pas une stabilité d’EDS : il reste à construire les
processus et l’intégrale stochastique, puis à justifier les estimations de
martingales et le passage à la limite. La recherche dans la bibliothèque locale
n’a pas identifié de théorème prêt à utiliser donnant cette EDS scalaire,
sa densité ou la régularité parabolique classique requise. La construction
faible périodique ci-dessus évite cette difficulté pour la seule existence
faible ; elle ne fournit pas encore les propriétés classiques manquantes.

### Ce qui reste dans ce bloc

1. Partir des courbes scalaires faibles effectivement construites ; établir
   leurs densités q_n lisses strictement positives et produire g_n. Leur
   équation faible et leur loi initiale sont déjà démontrées.
2. Construire la diffusion cible et sa densité sous les hypothèses originales.
3. Prouver la stabilité et identifier la limite de la même suite q_n à cette cible.

Les points 2 et 4 restent donc **partiels**, même si toutes les estimations
ci-dessus et la construction faible sont démontrées.

Validation de ce complément :

- `lake build LSV` : succès, 4 305 tâches ;
- `lake env lean Inspect.lean` : succès ;
- `lake env lean Verify.lean` : succès, 2 009 déclarations contrôlées ;
- dépendances axiomatiques limitées à `propext`, `Classical.choice`, `Quot.sound` ;
- aucun `sorry`, `admit`, `axiom`, `native_decide` ou `unsafe` dans les
  treize nouveaux modules, après retrait des commentaires.

Les treize modules représentent 1 397 lignes de source, sans que ce nombre
mesure un pourcentage de la preuve globale. Journaux :
`/tmp/lsv-scalar-points24-build.log`,
`/tmp/lsv-scalar-points24-signatures.log`,
`/tmp/lsv-scalar-points24-axioms.log`.

## Identification et convergence des lois initiales — étape fermée

Quatre modules supplémentaires apportent 20 théorèmes et 5 définitions :
`PeriodicGaussianTestIdentity`, `PeriodicGaussianLawIdentity`,
`ConcreteInitialGaussianBudget` et `GaussianInitialNarrowConvergence`.

- Le dépliage de la somme gaussienne est démontré contre un test continu
  périodique. L'intégrabilité sur la droite justifie la sommation sous
  l'intégrale ; elle n'est pas remplacée par une hypothèse supplémentaire.
- Deux applications de cette identité et Fubini traitent un test conjoint
  quelconque. On obtient une égalité de **mesures jointes** entre la densité
  initiale construite et la projection de la loi perturbée par deux bruits
  gaussiens indépendants. Les coordonnées de la loi originale restent libres
  d'être dépendantes ; celle-ci peut aussi être singulière ou ponctuelle.
- `initialData_gaussian_uniform` donne la borne du moment gaussien de la
  densité concrète sur chaque rectangle centré. La constante dépend seulement
  de λ et du moment initial d'ordre exponentiel 2λ, pas de n ni des périodes.
  C'est le budget initial du livre (chapitre 6, « Initial law and its
  approximation »), avec un choix admissible de la variance de convolution.
- `actual_gaussian_density_budget_from_initialDensity` réutilise cette
  identification pour la densité d'occupation de la construction sur le tore.
  La courbe scalaire et la limite forte sur le tore restent ses entrées ;
  cette étape ne prouve pas leur existence depuis les coefficients originaux.
- `initialCenteredLaw_density` identifie explicitement la loi recentrée à la
  mesure de densité `initialData.p`, translatée du rectangle [0,Lx]×[0,Ly].
  Les frontières des rectangles sont traitées par égalité presque partout
  pour Lebesgue puis par absolue continuité de la mesure de densité.
- `initialCenteredLaw_tendsto` démontre la convergence étroite de cette
  même suite vers μ₀. La projection devient l'identité sur chaque trajectoire
  de perturbation lorsque les périodes grandissent. La convergence dominée
  contre les tests continus bornés conclut. Aucun moment initial n'est requis
  pour cette convergence elle-même.

La convergence des **lois à l'instant initial** est donc prouvée. La trace
initiale de la future solution sur l'espace entier reste à établir lors de
l'extraction des courbes de lois ; elle ne découle pas de ce seul résultat.

Validation : compilation complète réussie (4290 tâches), `Inspect.lean` et
`Verify.lean` terminés sans erreur. Les 1945 déclarations contrôlées ne
dépendent que de `propext`, `Classical.choice` et `Quot.sound`.
Les quatre modules ne contiennent ni `sorry`, ni `admit`, ni axiome ajouté.
Ces contrôles valident leurs énoncés, pas les étapes globales encore ouvertes.

## Données initiales et score scalaire — nouvelle étape

Les sept modules `PeriodicGaussianKernel`, `PeriodicMeasureConvolution`,
`PeriodicGaussianInitialDensity`, `OriginalGaussianInitialAssembly`,
`ScalarScoreCoercivity`, `ScalarScoreFluxCancellation` et `ScalarScoreEnergy`
ajoutent 54 théorèmes et 16 définitions aux contrôles de signatures et d'axiomes.

Validation du tour précédent : compilation complète réussie (4286 tâches),
`Inspect.lean` et `Verify.lean` terminés sans erreur. Les 1920 déclarations
du contrôle d'axiomes ne dépendent que de `propext`, `Classical.choice`
et `Quot.sound`. Aucun `sorry`, `admit` ou axiome analytique n'a été ajouté.
Cette validation concerne les énoncés présents, pas les étapes ouvertes ci-dessous.

### Construction initiale effective

- Le noyau est la somme des densités gaussiennes translatées par la période,
  avec la variance exacte ε. Sa convergence, sa positivité, sa périodicité,
  sa régularité C∞ et sa masse un sont démontrées. La formule de Jacobi theta
  sert uniquement à prouver la régularité d'une série explicite, et n'impose
  aucune hypothèse analytique aux coefficients originaux.
- La convolution contre n'importe quelle probabilité sur R² est C∞. Les
  dominations de tous les ordres proviennent des périodes du noyau, et ne
  sont pas des hypothèses sur la loi. La preuve fonctionne aussi pour des
  noyaux à valeurs dans un espace de Banach.
- `gaussianInitialDensity` est positive, périodique et de masse un. Son intégrale
  en y est exactement `gaussianInitialMarginal`. Les coordonnées initiales
  peuvent être dépendantes et la loi peut être singulière ou ponctuelle.
- `initialGaussianVariance` est un choix concret ε_n > 0 tel que ε_n → 0,
  ε_n ≤ 1/(4(n+1)) et 8 λ₀ ε_n ≤ 1. Ce choix est compatible avec le
  budget gaussien existant. Le transfert des moments à la densité est désormais
  démontré par `initialData_gaussian_uniform` (voir l'étape ci-dessus).
- `OriginalLSVCoefficientValues.initialData` combine ces densités avec les
  coefficients concrets du tour précédent, dans le type `TorusLSVData`.
  La masse et la marginale initiale sont effectivement démontrées.
  `rectangleCoefficients` transporte simultanément les cinq coefficients
  des coordonnées centrées [-R,R] aux coordonnées [0,2R]. Ce décalage est
  aussi celui du noyau initial, y compris pour V(t,x,y) et rho(t,x,y).

**Raccordement désormais fermé :** l'égalité de mesures, le transfert du
moment initial et la convergence étroite des lois initiales recentrées sont
démontrés dans les quatre modules ci-dessus. Les anciens lemmes génériques
restent disponibles ; le nouveau raccordement établit leur entrée `hinit`
pour la densité gaussienne concrète.

### Estimations spatiales du score

Pour S=q'/q et chaque entier n≥0, l'intégration par parties et Cauchy–Schwarz
donnent les identités des moments de degré 2n+2 et leur coercivité. En
particulier, la masse un entraîne I₂²≤J₂ avec constante exactement un.
La cancellation spatiale des flux des moments pairs est prouvée avec les
vraies dérivées de la même q. La vitesse F=aS/2+(a'+a)/2 est identifiée à
la divergence de l'opérateur scalaire déjà utilisé par la construction.
Pour chaque exposant pair p=2n+2, avec P=p(p−1), l'estimation spatiale
est démontrée sous la forme

    R_p ≤ -(P a_min/4) J_p + (P K²/(2 a_min))(I_(p−2)+I_p).

Pour p=2, on obtient pour l'expression spatiale du taux R₂ :

    R₂ ≤ -(a_min/2) J₂ + (K²/a_min)(1+I₂)
       ≤ -(a_min/2) I₂² + (K²/a_min)(1+I₂).

Ici K borne |a'|+|a''|. Aucun minimum de q, moment du score initial ou
troisième dérivée de a n'entre dans ces constantes.

**Mise à jour :** cette limitation de l’étape spatiale est désormais levée
pour les courbes scalaires compatibles, par les modules décrits ci-dessus.
L’ancien `endpoint_score_uniform_bound` reste un résultat distinct dont la
constante dépend de la courbe ; le nouveau budget uniforme passe par
`scalar_score_uniform_constant` et `original_scalar_uniform_score_budget`.

### Prochaines fermetures nécessaires pour cette demande

1. La solution scalaire faible pour les a_n concrets est désormais construite.
   Établir sa positivité et sa régularité classiques pour produire
   `SmoothPeriodicScalarCurve`, qui reste à construire pour le coefficient recherché.
2. **Fait pour une courbe compatible :** dérivation temporelle, comparaison
   sans dépendance au score initial et bornes pour tous les exposants p>0.
3. Identifier la limite de q_n avec la marginale cible, en utilisant les
   erreurs de coefficients déjà démontrées et une vraie stabilité scalaire.

## Construction des coefficients — nouveau raccordement vérifié

Quatorze modules, de `FactorPeriodization` à
`OriginalLocalVarianceStability`, ajoutent 93 énoncés publics vérifiés.
Ils construisent des coefficients concrets ; aucune solution scalaire,
limite compacte ou inégalité d'entropie n'est une entrée de ces résultats.

### Dérive et diffusion du facteur

`originalDriftApproximation_properties` ferme la jonction périodique de
la dérive lissée. La somme périodique est localement finie ; elle coïncide
avec le coefficient coupé sur une bande contenant la cellule centrée et
ses bords. La périodicité, la régularité lisse, la croissance commune G0,
la borne unilatérale dans les coordonnées centrées et la convergence
presque partout sont démontrées. Aucune dérivée de b n'intervient.

`originalDiffusionApproximation` joint la convolution de l'extension en
temps de eta à la constante eta_+. La positivité et la borne supérieure
sont préservées, et les inverses ont une enveloppe G0 commune. Une borne
inférieure strictement positive est obtenue pour chaque approximation ;
elle dépend de l'indice et n'est pas exigée pour le coefficient original.

`CoefficientTimeExtension` dérive par Fubini l'identité de dérivée faible
de l'extension en temps. Les hypothèses sur les dérivées restent presque
partout. Une construction de représentant mesurable traite les
enveloppes G0 sans convertir silencieusement une borne presque partout
en borne ponctuelle. `OriginalFactorDiffusionAssembly` obtient la borne
G0 de la dérivée sur tout le relèvement périodique, puis les convergences
locales L1 de la diffusion et de sa dérivée.

### Coefficient local et erreur utilisable dans la stabilité scalaire

`originalLocalVarianceApproximation_properties` construit a_n à partir
de a et de ses deux dérivées faibles spatiales : extension constante en
temps, convolution, coupure et jonction périodique. Il démontre :

- a_- <= a_n <= a_+ partout ;
- régularité lisse et périodicité ;
- borne commune globale de |d_x a_n| + |d_xx a_n| ;
- convergence presque partout simultanée des valeurs et des deux dérivées.

`LocalCoefficientStrongConvergence` donne la convergence locale L1 des
coefficients joints et de leurs deux dérivées ; le cas original s'obtient
en les appliquant aux extensions en temps déjà vérifiées. Un énoncé
explicite est fourni pour les valeurs originales.

`originalLocalVarianceApproximation_stability_error` construit, pour
chaque compact spatial, des fonctions mesurables e_n >= 0 avec

    |a_n(t,x)-a(t,x)| <= e_n(t) pour tout x dans le compact, p.p. t,
    intégrale de e_n(t)^2 sur [0,T] -> 0.

La continuité spatiale utilisée est celle des représentants C1,1 choisis
dans H1. Aucune continuité en temps n'est demandée. Le contrôle est
déduit des bornes de dérivées et de la convergence des convolutions, et
non supposé. Ce résultat prépare la stabilité scalaire ; il ne construit
pas encore la diffusion scalaire ni sa densité.

### Variance dépendant du prix, corrélation et famille commune

Onze modules supplémentaires, de `SpaceTimeCoefficientMollifier` à
`OriginalPeriodicCoefficientAssembly`, ajoutent 73 théorèmes, ainsi que
deux déclarations construites incluses dans le contrôle des axiomes
(la mesure du noyau est une probabilité ; la famille périodique est
effectivement définie).

Le noyau positif normalisé en (t,x,y) et sa convolution sont explicites.
`HasWeakCoefficientDerivative` désigne la véritable identité d'intégration
par parties avec tous les tests lisses à support compact. La commutation
de convolution et dérivée faible est démontrée avec le noyau réfléchi
comme test. Fubini raccorde les dérivées spatiales par sections à cette
identité en espace-temps, y compris après extension par zéro en temps.
Aucune dérivée temporelle n'est demandée.

`CoordinatePeriodization` démontre la régularité de la somme périodique
par finitude locale. Son application successive aux coordonnées prix et
facteur justifie les deux jonctions, jusque dans un voisinage des bords
de la cellule. Les valeurs et les dérivées ont des enveloppes communes
indépendantes de n, du temps et du prix. Les bornes des dérivées originales
restent presque partout : elles ne sont pas transformées en hypothèses
ponctuelles.

`OriginalPriceDependentCoefficients` construit ell_n et rho_n et prouve :

- la régularité lisse et les deux périodicités ;
- la conservation de |rho_n| <= rho_* ;
- la croissance subquadratique commune de ell_n ;
- les enveloppes G0 communes de V_n = exp(ell_n) et V_n^{-1} ;
- les enveloppes G0 et convergences presque partout des dérivées dans
  les directions autorisées : x et y pour ell, seulement y pour rho ;
- les convergences presque partout des coefficients, pour la même suite.

`OriginalVarianceGeometry` vérifie les deux périodicités de V_n, des
bornes supérieures et inférieures strictement positives pour chaque n,
et log(V_n)=ell_n avec identification de ses dérivées. Ces bornes fixes
dépendent de n ; aucune borne inférieure uniforme de v n'est ajoutée.
`OriginalPriceDependentConvergence` démontre aussi les convergences locales
L1 de ell_n, V_n, V_n^{-1}, rho_n et des dérivées indiquées, sur tout compact
de [0,T] × R². Aucune densité LSV limite n'est utilisée dans ces preuves.

Enfin, `OriginalLSVCoefficientValues.periodicCoefficients` produit réellement
l'objet `PeriodicLSVCoefficients` attendu par la construction de Fourier,
avec a_n, b_n, eta_n, V_n et rho_n au même indice et sur le même tore.
Ses champs sont identifiés aux familles explicites ; la marge de corrélation
et les bornes inférieures propres à chaque tore sont démontrées.
Le type d'entrée rassemble seulement les hypothèses sur les valeurs
originales. Les hypothèses et budgets de dérivées restent dans les théorèmes
spécifiques, et ne sont pas cachés dans cet objet de valeurs.

**Choix d'approximation.** Pour ell, la coupure spatiale est appliquée
après la convolution, alors que le livre la place avant. Il s'agit d'une
autre famille admissible : les bornes, identités de dérivées, jonctions et
convergences nécessaires ci-dessus sont démontrées pour cette famille.
L'identité avec la formule littérale du livre n'est pas revendiquée.
La variante spéciale conservant l'indépendance en x, utilisée notamment
pour certaines régularisations du dénominateur, reste à raccorder : une
coupure en x peut introduire une dépendance en x à indice fini.

### Ce que cette étape ne ferme pas

Les cinq coefficients et les données initiales sont construits. L'identification
de la mesure initiale et sa convergence sont désormais démontrées (voir le
début de ce document). q_n, ses scores uniformes en temps et l'objet complet
`SmoothPeriodicScalarCurve` restent à construire. Le raccordement de tous les budgets à une famille de solutions
et aux tores croissants reste à faire. Les énoncés nouveaux portent sur
les coefficients, et ne prouvent pas à eux seuls l'existence globale LSV.

## Raccordements gaussiens précédemment vérifiés

### Test exponentiel de la loi effectivement construite

`LSV/ActualGaussianBalance.lean` ferme le raccordement précédemment ouvert :

1. intégrabilité des générateurs de tests du facteur à chaque temps, même
   lorsque l'on ne possède pas de densité de la loi à ce temps ;
2. intégration de l'identité ponctuelle des sources de Taylor ;
3. identité d'évolution des polynômes sur chaque intervalle fermé de [0,T] ;
4. passage à l'exponentielle pour les deux extrémités et le terme source ;
5. décroissance du moment exponentiel sous les inégalités primitives de
   Lyapunov du générateur.

`actual_factor_exponential_balance` ne reçoit ni identité d'évolution
exponentielle, ni convergence de sources, ni moment gaussien en hypothèse.
Il les dérive de la loi `torusLawReal hg L`, construite à partir de la même
limite forte `L`. La comparaison conserve aussi l'extrémité initiale.

### Borne gaussienne, coordonnées centrées et lois initiales

`LSV/ActualUniformGaussian.lean` construit le test périodique

    U(y-L/2) = 1 + (sin(pi*(y-L/2)/L)/(pi/L))^2

sur le rectangle [0,L] de la formalisation. Le facteur physique est donc
`y-L/2`, qui appartient à [-L/2,L/2]. Cela évite d'appliquer une estimation
valable sur un intervalle centré à un représentant non centré.

`actual_centered_gaussian_moment` démontre le moment de la loi effective à
partir des bornes primitives de la dérive et de la diffusion et d'une
identité explicite de loi initiale gaussienne. Il construit lui-même le
test sur le tore et vérifie ses dérivées et les bornes de son générateur.

`exists_torus_family_uniform_gaussian` sélectionne effectivement les
systèmes finis résolus et leurs limites pour toute famille de données
auxiliaires satisfaisant les bornes communes. L'exposant et la constante
ne dépendent pas des périodes. La famille des données auxiliaires reste
une entrée ; ce n'est pas encore la famille construite depuis (H1)--(H5).

`actual_centered_weight_budget` raccorde ce moment aux poids boréliens
dominés par une exponentielle quadratique. Il ne suppose pas le moment.

`LSV/GeneralInitialGaussian.lean` retire la restriction à une masse de
Dirac pour cette estimation. Il définit la loi obtenue en ajoutant un
bruit gaussien à une loi initiale quelconque, puis en projetant sur le
tore. `gaussian_mixture_initial_bound` utilise seulement

    intégrabilité de exp(2*lambda0*y^2) sous la loi initiale,
    8*lambda0*epsilon <= 1.

Le premier point vient du moment initial du livre en choisissant
`lambda0 = c/4` si le moment disponible est exp(c*y^2) :
exp(2*lambda0*y^2) <= exp(c*y^2), avec la marge stricte demandée
dans la construction du livre. Le second règle
la taille des approximations ; ce n'est pas une condition supplémentaire
sur les coefficients ou sur la loi initiale.

`actual_gaussian_general_initial` prouve le moment effectif avec cette
loi initiale générale. `actual_gaussian_density_budget` le transfère à la
densité de la même mesure d'occupation : l'intégrale sur tout l'intervalle
est bornée par T fois la constante initiale. Aucune densité à chaque temps
n'est supposée pour ce transfert.

### Construction concrète de la dérive lissée

`LSV/CoefficientMollifierBounds.lean` établit les bornes de convolution
en conservant le caractère unilatéral de la condition sur b. Une borne
locale sur [-3,3], déduite de G0, suffit près de zéro ; la partie rentrante
de la dérive n'a pas à être bornée globalement. Toutes les constantes
peuvent être prises communes aux coupures et aux noyaux de rayon <=1.

`LSV/ConcreteDriftApproximation.lean` instancie ces résultats avec :

- l'extension nulle en temps du livre ;
- les noyaux positifs C-infinis normalisés `lsvKernel n`, de rayon 1/(n+1) ;
- des coupures explicites égales à un jusqu'à n+1 et nulles hors 2(n+1) ;
- la convolution effective `smoothedFactorDrift n b`.

Il démontre la régularité C-infinie, les enveloppes G0 communes, une borne
quadratique unilatérale commune, la convergence presque partout vers b
et l'annulation hors |y| < 2(n+1)+1. Cette dernière laisse une bande où
effectuer la jonction périodique. Cette jonction est désormais construite
dans `FactorPeriodization`, avec rayon 2(n+1)+2 pour conserver une marge
autour des bords de la cellule. L'assemblage des cinq coefficients de la
branche réelle G0 est désormais démontré, comme indiqué plus haut.
Aucune dérivée spatiale ou temporelle de b n'est ajoutée.

## Correspondance avec l'ancien programme en six étapes

Ce regroupement historique ne remplace pas les quinze points de référence.

| Étape | État réel |
| --- | --- |
| 1. Approximations depuis les hypothèses originales | Les cinq coefficients sont construits et assemblés dans `PeriodicLSVCoefficients`, avec bornes et convergences. Les dérivées autorisées de a, eta, ell et rho sont raccordées aux dérivées faibles originales ; aucune dérivée de b ou de rho en x n'est ajoutée. L'erreur spatiale de a a un budget L2 en temps tendant vers zéro. La densité initiale, sa masse, sa marginale, son identification à la loi projetée, ses moments et sa convergence sont démontrés ; restent la courbe scalaire et ses scores en temps, ainsi que le raccordement des budgets à la famille de solutions. |
| 2. Estimations uniformes | Le test exponentiel et la borne gaussienne sont maintenant démontrés pour les lois effectives à données auxiliaires appropriées, avec transfert à la densité et aux poids. Les données d'approximation, les scores scalaires et tous les budgets communs d'entropie doivent encore être assemblés. |
| 3. Compacité sur l'espace entier | Les résultats sur tore fixé et des outils d'exhaustion existent. L'extraction sur les tores croissants construits depuis les hypothèses du livre reste à réaliser. |
| 4. Identification des flux | Effectuée pour le tore auxiliaire fixé. Des lemmes de produits pondérés existent ; leur application commune à la limite de l'étape 3 reste à fermer. |
| 5. Lois et reconstruction stochastique | La courbe de lois sur le tore, sa trace et son équation sont construites. La courbe sur l'espace entier, la superposition, les mouvements browniens, l'EDS et le vrai martingale final restent à formaliser. |
| 6. Énoncé final sous les seules hypothèses du livre | Absent. Aucun énoncé conditionnel sur des approximations ou des lois déjà données ne doit être présenté comme ce théorème final. |

## Dépendance encore déterminante

`SmoothPeriodicScalarCurve` contient notamment une fonction q lisse,
positive, solution de l'équation scalaire et portant la bonne donnée
initiale. Les résultats de construction non linéaire utilisent cet objet.
**La courbe faible correspondante est construite ; sa régularité et sa
positivité classiques restent à établir pour construire cet objet.**
La compilation des systèmes non linéaires ne constitue pas une preuve de
l'existence de cette entrée scalaire.

L'égalité `hinit` entre `g.initialTorusLaw` et la projection de la loi
initiale mollifiée reste une entrée de certains lemmes génériques. Pour la
densité initiale concrète, cette égalité est désormais démontrée par
`PeriodicGaussianLawIdentity`, avec transfert du budget initial et convergence
étroite. Elle ne figure donc plus parmi les obligations initiales ouvertes.
La construction de la courbe scalaire complète reste nécessaire.

Les nouveaux résultats concernent la branche réelle à croissance G0.
Ils ne terminent pas séparément les branches positives/Heston, E2 ou
variance singulière du théorème unificateur.

## Vérification

Les onze modules de ce complément sont importés par `LSV.lean`. Les 73
théorèmes et les deux déclarations construites sont ajoutés à `Inspect.lean`
et `Verify.lean`, en plus des 1 775 déclarations du checkpoint précédent.
La vérification complète a réussi :

- `lake build LSV` : succès, 4 253 tâches ;
- `lake env lean Inspect.lean` : succès, aucune erreur ;
- `lake env lean Verify.lean` : succès, 1 850 déclarations contrôlées ;
- seuls `propext`, `Classical.choice` et `Quot.sound` figurent dans les
  dépendances axiomatiques ; aucun `sorryAx` ;
- aucun `sorry`, `admit`, `native_decide`, `unsafe` ou `axiom` dans le
  code des modules LSV après retrait des commentaires.

Journaux de cette exécution :
`/tmp/lsv-price-dependent-coefficients-build.log`,
`/tmp/lsv-price-dependent-coefficients-signatures.log` et
`/tmp/lsv-price-dependent-coefficients-axioms.log`.
L'absence de `sorry` ne remplace pas l'examen des prémisses ci-dessus.
