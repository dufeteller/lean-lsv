> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

## État courant — existence faible calibrée G0 assemblée (28 novembre 2026)

Le [catalogue des résultats supplémentaires](../../FORMALIZED_RESULTS_CATALOG.md)
regroupe 55 familles au-delà du théorème LSV : calcul stochastique,
diffusions scalaires, calcul faible, BV, compacité et conditionnement.
Ses 71 énoncés représentatifs ont été contrôlés dans Lean ; leurs
hypothèses et limites sont précisées individuellement. Un
[index complet des déclarations](../../FORMALIZED_DECLARATIONS.csv) est également fourni.

Le théorème `LSV.OriginalLSVCoefficientValues.original_calibrated_weak_existence_point`,
dans [OriginalCalibratedWeakExistence.lean](../../LSV/Classical/OriginalCalibratedWeakExistence.lean),
construit depuis les hypothèses originales et un état initial déterministe une
solution de l'EDS LSV réelle, avec la vraie espérance conditionnelle, la
calibration à chaque temps, la régularité des racines de la même densité et
la propriété de vraie martingale du prix exponentiel. La variance peut
dépendre de (t,x,y). Aucune solution ou convergence n'est fournie en entrée.

Le programme courant en sept points est fermé pour cette branche G0.
Cela ne couvre pas encore l'intégralité des autres branches du livre.
Voir le [statut courant](../../WHOLE_SPACE_COMPLETION_STATUS.md) et
l'[audit final G0](../../FINAL_G0_AUDIT.md).

Validation : `lake build LSV LSV.OriginalCalibratedWeakExistenceAudit`.
Les dix énoncés audités n'utilisent que les axiomes logiques standards
`propext`, `Classical.choice`, `Quot.sound`.

Les comptes rendus ci-dessous sont conservés comme historique ; leurs
anciennes listes de tâches ouvertes sont remplacées par ce checkpoint.

## Historique — moyennes C3 et enveloppe gaussienne (5 novembre 2026)

Les bornes C3 sont maintenant transmises aux vraies moyennes temporelles
de dérive et de covariance, à partir de coefficients seulement boréliens
en temps. La dérivation sous l'intégrale est démontrée ; aucune dérivée
temporelle n'est supposée. Les cinq paramètres du profil d'Euler normalisé
ont un budget C3 commun pour 0<h<=T, avec les deux pivots >=sqrt(epsilon).
La covariance est moyennée avant sa factorisation.

Pour le même profil réellement transporté F(t,h,x,z), y compris la source
chi_n*rho_epsilon(t), toutes les vraies dérivées spatiales d'ordre k<=3
vérifient une borne uniforme

    norm(D_x^k F(t,h,x,z)) <= B*(1+norm(z))^6*exp(-gamma*norm(z)^2).

B et gamma>0 sont choisis avant le temps, la cellule et les deux variables
spatiales, à epsilon et localisation fixés. Ce majorant et son produit
par norm(z)^3 sont intégrables. La régularité conjointe du profil fournit
la mesurabilité des dérivées partielles ; les véritables budgets intégrés
en x et z sont également démontrés. Aucun moment initial du prix ni
nouvelle dérivée des coefficients originaux n'est introduit.

Racines : `WholeSpaceGaussianAveragedC3`,
`WholeSpaceGaussianEulerProfileEnvelope` et
`WholeSpaceGaussianEulerProfileIntegrable`, dans `LSV/Classical`.
Le lot est contrôlé dans
[GAUSSIAN_PROFILE_ENVELOPE_AUDIT.json](GAUSSIAN_PROFILE_ENVELOPE_AUDIT.json).

## Raccordement précédent — adjoint Euler et Taylor fort

Les coefficients gaussiens et les vrais champs localisés ont désormais un
budget C3 uniforme en temps à epsilon/localisation fixés, sans renforcer
les hypothèses originales. La normalisation parabolique identifie exactement
le vrai noyau et ses paramètres de cellule, avec le jacobien correct et la
covariance intégrée avant factorisation.

La source chi_n*rho, son adjoint et sa mesure transportée sont raccordés.
La somme des erreurs intérieures est réduite au véritable résidu spatial
et à une erreur temporelle déjà démontrée convergente vers zéro. Les moments
gaussiens et le reste de Taylor spatial en L1 sont vérifiés pour chaque
innovation fixée. Le nouveau lot ci-dessus ferme le passage C3 aux moyennes
de cellule et l'enveloppe uniforme intégrable des dérivées du profil.
Restent la différentiation des moments sous l'intégrale et la disparition
de la somme des résidus spatiaux.

Les points 14 et 15 restent ouverts. Voir le
[statut détaillé](../../WHOLE_SPACE_COMPLETION_STATUS.md) et le
[rapport de contrôle du lot](ADJOINT_EULER_PREPARATION_AUDIT.json).

## Programme de référence

Le [programme accepté en quinze points](../../WHOLE_SPACE_COMPLETION_STATUS.md#programme-de-référence-accepté--28-octobre-2026)
reste la référence. Les critères de clôture n'ont pas été réduits.

## État actuel — densité globale construite, théorème LSV encore incomplet

Les points 1–10 sont fermés pour la branche réelle G0. Le point 11 est maintenant
fermé pour la même famille périodique : les vrais gradients des racines et les
dérivées brutes satisfont les estimations intégrées uniformes sur [delta,T].
La famille est choisie avant les intervalles et les exposants.

`original_whole_space_density_subsequence` construit depuis les hypothèses
originales une même sous-suite et une même densité borélienne non négative,
de masse 1 presque partout en temps. La convergence est forte L1 sur
[0,T]×R² et presque partout. Les gradients localisés, la compacité locale,
les queues et le traitement de la frontière temporelle sont réellement
raccordés ; aucune densité ni compacité n'est donnée en prémisse.

`original_whole_space_weighted_density_subsequence` conserve ces mêmes objets
et ajoute la convergence des produits avec V_n, V_n inverse, eta_n inverse,
b_n et leurs puissances entières. Aucun moment initial du prix n'est ajouté.
Les marginales et les numérateurs conditionnels convergent fortement, et les
flux facteur b_n p_n et eta_n² p_n sont identifiés.

`original_whole_space_flux_core` construit également une courbe étroitement
continue avec la même occupation p, la trace initiale et la cible scalaire
à chaque temps. La positivité de la marginale est démontrée depuis la diffusion
scalaire ; M est un représentant borélien positif fini de son vrai quotient.
La masse et la convergence forte du flux calibré v_n p_n/M_n sont prouvées,
avec les deux flux facteur, pour les mêmes objets.

`original_whole_space_generator_fluxes` ajoute les multiplicateurs bornés
et le flux mixte pour la même densité. Les vraies équations périodiques
recentrées et leurs quatre flux sont identifiés. Le terminal
`original_whole_space_fokker_planck` passe les termes temporels, tous les flux
et la trace initiale à la limite, depuis les hypothèses originales.

Au sous-point 12.7, les deux dérivées faibles et les racines p^(1/r), 1<r<2,
sont maintenant raccordées pour la même densité. Les moments du poids prix,
sa convergence et sa positivité sont déduits des données G0. `original_whole_space_regular_fokker_planck` assemble les deux directions
avec Fokker–Planck pour la même densité. `C.law_equation` fournit aussi
l'évolution intégrée du vrai générateur à tous les temps. Les points 12 et 13
sont fermés dans cette branche ; la superposition stochastique et les branches
du théorème unificateur restent aux points 14 et 15.

Pour 14, `local_drivers_exists_global_brownian_reconstruction` construit,
à partir de conducteurs locaux donnés, les deux browniens normalisés et
leurs intégrales inverses globales, égales aux mêmes conducteurs presque
sûrement à tous les temps. Le quatrième moment nécessaire à la route de
Lévy est démontré, pas supposé. Il reste à construire les conducteurs LSV
depuis la courbe de Fokker–Planck.

`C.conditional_expectation` identifie le vrai quotient de la même densité
à une espérance conditionnelle. `C.process_conditional_expectation` le
transporte à tout processus mesurable ayant exactement les lois de C ;
ce processus reste à construire, et son existence n'est pas implicite.

`C.timeGaussianDensity_generator_equation` démontre l'équation linéaire
de la vraie densité régularisée, avec covariance moyenne + epsilon I,
dérive moyenne inchangée et donnée initiale convoluée. Les quatre flux
conservent leur budget L1 original, uniformément en epsilon. Les coefficients
sont réellement C1 en espace pour presque tout temps et ont un budget local
commun intégrable en temps ; le dénominateur admet un minorant local uniforme.
`C.timeGaussianLaw` empaquette maintenant ces mêmes densités en une courbe
étroitement continue. Sa trace initiale est la convolution de la vraie loi
initiale et sa convergence vers C est uniforme en temps contre chaque test
continu borné. `C.timeGaussianLaw_generator_equation` donne Fokker–Planck
directement pour ces mêmes lois. Aucun moment initial du prix n'est ajouté.

Dans la branche G0, `C.uniform_factor_gaussian_moment` transporte le vrai
moment gaussien à chaque loi de C. Il donne des bornes uniformes des quatre
normes de coefficients, puis des bornes locales C1 uniformes en temps pour
les coefficients régularisés. La borne L2 temporelle est ainsi démontrée ;
elle ne résulte pas d'une mise au carré injustifiée du seul budget L1.
`C.timeGaussianCholesky` construit ensuite la racine triangulaire effective
de la covariance, avec factorisation et bornes locales C1/L2 démontrées.

`original_localized_sde_approximations` construit maintenant, depuis les
seules données originales G0, une même C et de vraies EDS pour ses coefficients
régularisés et localisés. La chaîne d'Euler intègre les coefficients en temps ;
la tension, les cinq martingales de sa limite, les deux browniens et les
intégrales stochastiques sont démontrés sur une même loi P de chemins continus.
La loi initiale est exactement la convolution de la loi originale.
Aucun moment initial du prix ni régularité temporelle n'est ajouté.

`original_localized_weak_solutions` ajoute les vraies martingales du générateur
pour tous les tests lisses compacts, sur cette même P. Le reste de Taylor des
vrais noyaux, la somme des défauts, le conditionnement au passé et le passage
aux primitives continues sont démontrés. La formule d’Itô n’est pas supposée.

La comparaison des marginales locales avec la courbe **sans coupure**, la
non-explosion, le retrait des localisations et de la régularisation restent
ouverts. `KilledProcessNonExplosion` prouve l'implication depuis la domination
et Dynkin ; il ne construit pas cette domination. Le générateur localisé
coïncide réellement avec le générateur sans coupure sur le test de sortie
lorsque le rayon de localisation est choisi assez grand (indice 2n+1).
La courbe des vraies marginales de chaque loi de chemins est étroitement
continue, et sa formulation faible suit des martingales du générateur par
une formule de Fubini démontrée.

`original_localized_killed_approximations` construit maintenant aussi les
vraies lois avant sortie et leur occupation, avec Dynkin démontrée par
arrêt optionnel pour la même P. L'événement de survie reste exact à T ;
il n'est pas remplacé par une inégalité stricte contre un arrêt plafonné.
La nouvelle famille utilise l'indice 4n+3 pour laisser une zone tampon
entre le domaine de sortie et la région où les coefficients sont modifiés.

Le raccord entre chaîne d'Euler, récursion tuée, survie polygonale et
Portmanteau est vérifié, y compris avec des temps d'observation variables.
Il donne la comparaison continue **si les vrais défauts positifs tendent
vers zéro** ; cette condition analytique n'est pas encore établie.
La domination des occupations, l'épuisement des masses et le transfert
aux vraies marginales sont raccordés à cette comparaison et à la Dynkin
construite. Ils acceptent des lois P_n différentes sans couplage commun.

`localizedGaussianEuler_family_of_defects` conserve maintenant les mêmes
probabilités P_n pour cette chaîne d'implications. Les défauts restent une
entrée analytique explicitement ouverte. Leur traitement dispose désormais
d'une vraie densité triangulaire des noyaux Euler, d'une densité L1 de leur
transport et d'une décomposition en résidu intérieur et entrée extérieure.
La référence gaussienne vérifie une équation temporelle forte en L1 et la
continuité W2,1 jusqu'à zéro. Le reste adjoint intérieur o(h), nécessaire
pour sommer les défauts, n'est pas encore démontré.

`C.price_expectation` conserve le premier moment exponentiel de la même
courbe, sans demander de moment initial supérieur. `C.price_martingale`
donne ensuite une vraie martingale sous deux prémisses intermédiaires
explicites : un processus de ces marginales et la propriété de martingale
locale de son prix. Il reste à les construire pour les processus LSV.

Pour les budgets restreints, la dualité Lr, le passage aux dérivées faibles
de la même racine limite et la règle de chaîne inverse vers p sont démontrés.
`spaceTime_density_root_and_raw_gradient_limit` conserve l'exposant exact,
sans moment supplémentaire. L'application aux vraies approximations M1–M3,
Heston et aux autres branches reste ouverte.

Voir [le programme détaillé et son état](../../WHOLE_SPACE_COMPLETION_STATUS.md) et
[le rapport de compilation et d'axiomes](PLANAR_EULER_PATH_AUDIT.json).
Validation centrale : **5 383 tâches de compilation, 5 831 signatures et
6 175 contrôles d'axiomes**, tous réussis. Le lot enregistré comprend 71 modules,
368 déclarations publiques et 7 186 lignes ; les 1 441 sources locales ont été
contrôlées sans preuve admise ni axiome ajouté. Seuls `propext`,
`Classical.choice` et `Quot.sound` figurent dans les dépendances.
Les points 14 et 15 restent ouverts. Les checkpoints suivants sont historiques.

## Checkpoint précédent — neuf étapes scalaires fermées

Les **neuf étapes du sous-programme scalaire sont fermées**. Le théorème
`OriginalLSVCoefficientValues.scalarEuler_exists_positive_gaussian_density`
part des coefficients originaux, de (H1) et d'une probabilité initiale
quelconque. Il produit une même loi P de trajectoires continues, son Brownien
W, l'EDS originale, la bonne loi initiale, l'équation de Fokker–Planck,
une densité borélienne strictement positive à chaque temps positif et la
convergence de toute la famille des lois périodiques recentrées q_n vers
ces mêmes marginales, uniformément en temps contre chaque test continu borné.

Le noyau est la vraie série de paramétrix d'un représentant borélien du
coefficient, égal au coefficient original pour presque tout temps et tous
les points d'espace simultanément. Les courbes Dirac à chaque instant de
départ sont effectivement construites depuis H1. Leur identification donne
le signe et Chapman–Kolmogorov ; la minoration locale, puis le chaînage
quantitatif, donnent la minoration gaussienne globale. Aucune de ces
conclusions n'est supposée dans l'énoncé terminal. Le coefficient de l'EDS
et de l'équation marginale terminales reste le coefficient original.

Pour une loi initiale quelconque, les deux bornes de densité sont des
**mélanges gaussiens contre cette loi**. Pour une loi de Dirac, elles donnent
les bornes gaussiennes centrées usuelles. Aucun moment initial ni continuité
temporelle du coefficient n'est ajouté.

L'étape 4 est portée par les théorèmes séparés d'existence forte, d'unicité
trajectorielle et de stabilité sous les mêmes hypothèses H1. L'existence
forte utilise la filtration relative complétée, explicitement construite.
La convergence forte à donnée initiale commune ne suppose aucun moment
de position. Avec deux données initiales différentes, seule leur différence
doit satisfaire le budget L2 annoncé. Les approximations fortes sont des
processus sur la droite entraînés par les coefficients périodisés relevés ;
les lois périodiques recentrées q_n constituent une autre famille, identifiée
séparément à la même cible scalaire.

Cette clôture concerne les points **2 et 4 du programme général**, pour la
branche réelle G0. Le théorème LSV couplé sur l'espace entier reste ouvert :
les points 8 à 15 du tableau général conservent leurs limites documentées.
Les sections suivantes sont des checkpoints historiques ; le présent bilan
et les tableaux de référence prévalent.

Validation du bloc gaussien et de son assemblage : **71 modules,
392 déclarations publiques, 7 459 lignes**. Compilation complète réussie
(4 886 tâches), 3 989 contrôles de signatures et 4 333 contrôles d'axiomes.
Les 941 sources locales ont été contrôlées sans `sorry`, `admit`, `axiom`,
`unsafe` ou `native_decide` hors commentaires et chaînes. Seuls `propext`,
`Classical.choice` et `Quot.sound` apparaissent dans les dépendances.
Rapport conservé : [SCALAR_NINE_STAGE_AUDIT.json](SCALAR_NINE_STAGE_AUDIT.json).

## Checkpoint précédent — outils maximaux pour la stabilité (4 novembre 2026)

Trois modules ajoutent l'inégalité de Doob L2 sur grilles finies puis sur
trajectoires continues, ainsi qu'un Gronwall quantitatif pour une erreur
seulement mesurable et bornée. La borne porte sur la vraie norme uniforme
de la trajectoire : son intégrabilité quadratique est une conclusion, et
non une hypothèse. Le passage aux trajectoires utilise Fatou et des grilles
qui approchent chaque temps, sans exiger qu'elles soient emboîtées.

`DoobL2Finite`, `DoobL2Continuous` et `BoundedQuantitativeGronwall` sont
compilés et enregistrés dans les contrôles de signatures et d'axiomes.
Validation : 4 759 tâches de compilation, 3 397 signatures et 3 741 contrôles
d'axiomes, sans hypothèse axiomatique supplémentaire ni preuve admise.

**La stabilité du point scalaire 4 reste ouverte.** Il faut encore appliquer
ces outils aux différences des intégrales et des solutions effectives,
puis aux coefficients approchés du livre. Les états des étapes 5–9 sont
inchangés. L'objectif automatique a été retiré par l'utilisateur pendant
ce bloc ; les fichiers commencés ont été terminés et vérifiés avant l'arrêt.

## Avancée précédente — existence forte scalaire et transport effectif de l’EDS (4 novembre 2026)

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

## Avancée précédente — EDS scalaire originale construite (4 novembre 2026)

`scalarEuler_exists_weak_sde` construit, depuis les données originales de
(H1) et une probabilité initiale quelconque, une même loi P sur C([0,T], R),
un Brownien W et une intégrale J tels que, simultanément à tous les temps,

    Z_t = Z_0 - (1/2) ∫_0^t a(s,Z_s) ds + J_t,
    J_t = ∫_0^t sqrt(a(s,Z_s)) dW_s.

La seconde égalité est formalisée par `IsUniformGridItoIntegral` : une
construction par complétion L2 des intégrales élémentaires prévisibles sur
les grilles uniformes. Le prédicat exige à la fois la convergence des
intégrandes dans L2(dt dP) et celle des sommes stochastiques dans L2(P).
L'indépendance du choix de ces approximations est démontrée, ainsi que
l'unicité simultanée de toutes les versions continues. L'isométrie exacte
sur chaque [0,t] est vérifiée dans `IsUniformGridItoIntegral.isometry`.
Cette construction suffit à l'intégrande scalaire borné ; elle ne revendique
pas une théorie d'Itô générale pour tous les intégrandes localement intégrables.

La convergence des coefficients inverses vers sqrt(a(s,Z_s)) est démontrée
par différentiation de Lebesgue et convergence dominée. Elle conserve les
moyennes temporelles du coefficient borélien ; aucune continuité en temps
ni aucun moment initial n'est ajouté. L'extension hors de [0,T] est identifiée
au coefficient original à tous les temps de l'EDS.

**Les étapes 1, 2 et 3 du sous-programme scalaire sont fermées.**
Depuis ce checkpoint, l’unicité trajectorielle est démontrée (voir ci-dessus).
L’existence forte, les bornes gaussiennes de la densité et l’identification
avec la cible analytique q restent à démontrer. Les points
2 et 4 du programme global restent donc partiels. Le théorème LSV du livre
n'est pas encore formalisé de bout en bout.

Validation : compilation complète réussie (4 715 tâches), 3 218 contrôles
de signatures et 3 562 contrôles d'axiomes. Dix modules, 49 déclarations
publiques et 1 095 lignes ont été ajoutés. Contrôle lexical sur 783 sources
locales : aucun `sorry`, `admit`, `axiom`, `unsafe` ou `native_decide` hors
commentaires et chaînes. Seuls `propext`, `Classical.choice` et `Quot.sound`
apparaissent. Bilan : `/tmp/lsv-inversion-validation.json`.

## Checkpoint précédent — martingales et variation quadratique scalaires (4 novembre 2026)

Le théorème `scalarEuler_exists_martingale_quadratic_variation` construit,
depuis les coefficients originaux de (H1) et une probabilité initiale
quelconque, une même loi P sur C([0,T], R), limite des lois d'Euler effectives.
Sous cette loi, pour la filtration naturelle des coordonnées,

    A_t = intégrale de 0 à t de a(s,Z_s) ds,
    M_t = Z_t - Z_0 + A_t/2,
    M et M²-A sont des martingales.

Les identités sont démontrées d'abord dans le schéma, puis à la limite contre
tous les tests continus bornés du passé, enfin pour tous les événements de
la filtration naturelle. Les erreurs hors grille et de compensateur sont
contrôlées en quatrième moment. Aucun moment de Z_0, ni continuité temporelle
de a, n'est ajouté.

La variation quadratique de M est identifiée par une convergence effective :
les sommes de carrés des incréments sur toute famille de partitions
déterministes de maille tendant vers zéro convergent vers l'incrément de A
en moyenne quadratique. La preuve établit l'orthogonalité des résidus et
une borne explicite d'erreur. A est continu, croissant, adapté et nul en zéro.

Depuis ce checkpoint, le Brownien et l’EDS scalaire ont été construits
(voir ci-dessus). L’identification des marginales avec q et la positivité
stricte de la densité restent ouvertes. Les points 2 et 4 ne sont pas déclarés fermés.
Voir [le bilan scalaire](SCALAR_STOCHASTIC_CONSTRUCTION_STATUS.md).

Compilation complète réussie : 4 656 tâches. Les 25 nouveaux modules
contiennent 118 déclarations publiques (2 418 lignes). Les 2 986 contrôles
de signatures et les 3 330 contrôles d'axiomes réussissent ; seuls `propext`,
`Classical.choice` et `Quot.sound` apparaissent. Le contrôle lexical des
728 sources locales ne trouve aucun `sorry`, `admit`, `axiom`, `unsafe` ou
`native_decide` hors commentaires et chaînes. Journaux :
`/tmp/lsv-martingale-*` ; bilan : `/tmp/lsv-martingale-validation.json`.

## Étape précédente — approximation stochastique scalaire discrète (3 novembre 2026)

La construction précédente fournit une loi sur les trajectoires discrètes
par noyaux gaussiens et Ionescu–Tulcea. Les coefficients sont moyennés en temps
pour conserver la simple mesurabilité temporelle. Loi initiale, transitions
conditionnelles, marginales et caractéristiques locales sont identifiées sur
ce même espace. La propriété de martingale du prix discret est démontrée,
notamment depuis un point initial.

Chaque marginale après un pas possède une densité continue strictement
positive. Cette positivité à pas fixé ne donne toutefois pas une minoration
uniforme permettant de conclure à la positivité de la densité limite.

## Étape précédente — énergie totale, unicité scalaire et convergence de toute la suite (3 novembre 2026)

`scalarCenteredLaw_exists_whole_sequence_limit` construit maintenant, depuis
les coefficients originaux et une probabilité initiale quelconque, une
solution scalaire sur R avec sa densité borélienne, sa trace initiale et
la convergence de toute la suite q_n. Cette convergence est uniforme en
temps sur [0,T] contre chaque fonction continue bornée.

L'identité temporelle de l'énergie de résolvante est désormais démontrée à
partir des PDE. La preuve passe par une primitive L1 du potentiel, des
couplages avec les densités à d'autres instants, puis des partitions
symétriques et la convergence dominée. L'intégrabilité de la source jusqu'à
zéro permet d'inclure une loi initiale singulière. Aucune dérivée temporelle
des coefficients ni moment initial supplémentaire n'est ajouté.

`scalar_score_density_curve_unique` prouve l'unicité par Gronwall dans la
classe de solutions portant la borne de densité effectivement obtenue par
les scores. Toutes les limites de sous-suites sont prouvées appartenir à
cette classe ; leur unicité donne la convergence sans extraction.
L'identité d'énergie et l'intégrabilité de sa source ne sont plus des
hypothèses de cette unicité.

**Le point 4 reste partiel selon le programme accepté.** Le bloc énergie, unicité et convergence
est fermé, mais l'identification avec la loi de l'EDS scalaire du point 2
et la positivité stricte de la densité limite restent à formaliser.
Ce résultat ne prouve pas l'unicité du modèle LSV non linéaire couplé.

Validation : 12 modules et 43 déclarations ajoutés aux contrôles ;
compilation complète réussie (4 590 tâches), 2 743 signatures et 3 087
contrôles d'axiomes. Seuls `propext`, `Classical.choice` et `Quot.sound`
apparaissent. Le contrôle des 690 sources locales (projet, code tiers
inclus dans le projet et fichiers d'audit) ne trouve aucun `sorry`, `admit`,
`axiom`, `unsafe` ou `native_decide` hors commentaires et chaînes.
Journaux : `/tmp/lsv-scalar-closure-*`.

Les sections suivantes sont des checkpoints historiques ; elles ne
remplacent pas le bilan courant ci-dessus ni le programme de référence.

## Étape précédente — équation testée de résolvante et champ temporel (2 novembre 2026)

`scalarCenteredLaw_exists_resolvent_temporal_curve` prolonge la construction
concrète avec la même courbe, la même densité et la même extraction. Les tests
Rφ = K*φ sont construits, leurs jets bornés et leur identité de Green prouvés,
puis l'équation leur est effectivement appliquée. Les moments testés sont
absolument continus ; leurs identités temporelles de produit et de carré sont
prouvées à partir de seconds membres seulement intégrables.

Le champ F = (G(a p)-a p)/2, où
Gf(x)=∫exp(x-y) 1_{x<=y} f(y)dy, est identifié dans l'équation testée de u=K*q.
Sa mesurabilité jointe et son appartenance à L2((0,T)×R) sont déduites du flux
concret a p. Aucun moment ni densité de la loi initiale n'est requis.
Pour deux densités, le terme spatial de l'énergie est identifié à
2∫F w = ∫a w(U-U'-w), avec w=p-r et U=u_mu-u_nu ; son intégrabilité jusqu'à
zéro découle des budgets L2, sans hypothèse supplémentaire sur ce terme.

**L'identité temporelle de l'énergie spatiale totale reste ouverte.** Le carré
d'un moment testé n'est pas cette énergie. Les lemmes de Gronwall compilent,
mais l'inégalité/identité d'énergie nécessaire figure encore explicitement
dans leurs prémisses. Ils ne prouvent donc pas encore l'unicité de la PDE.
Le point 4 reste partiel : il faut fermer cette règle de chaîne temporelle,
puis l'unicité, la convergence de la suite entière et l'identification à la
cible du point 2. Aucun critère de clôture n'a été réduit.

Validation : dix modules et 48 déclarations enregistrées ; compilation
complète réussie (4 578 tâches), 2 700 signatures et 3 044 contrôles d'axiomes.
Seuls `propext`, `Classical.choice` et `Quot.sound` apparaissent. Le contrôle
des sources (669 fichiers du projet et deux fichiers d'audit) ne trouve aucun
`sorry`, `admit`, `axiom`, `unsafe` ou `native_decide` hors commentaires et
chaînes. Journaux : `/tmp/lsv-resolvent-temporal-*`.

## Étape précédente — tests bornés pour l'équation scalaire (2 novembre 2026)

`scalar_continuous_equation_bounded_test` étend l'équation intégrée, à chaque
temps, des tests compacts aux tests C∞ bornés dont les deux premières dérivées
sont bornées. Les approximants compacts et les dominations en espace et en
temps sont démontrés. Aucun moment initial ni régularité supplémentaire des
coefficients n'est ajouté. Les deux nouveaux modules compilent avec le projet
complet (4 567 tâches) et leurs 12 déclarations sont enregistrées dans les
contrôles de signatures et d'axiomes.

**Le point 4 reste partiel.** Restent l'application aux tests de résolvante,
l'évolution temporelle de l'énergie, l'unicité et la convergence de la suite
entière. L'identification à l'EDS cible dépend aussi du point 2, toujours
ouvert. Voir `WHOLE_SPACE_COMPLETION_STATUS.md` et les journaux
`/tmp/lsv-bounded-tests-*`.

## Étape précédente — énergie positive et dérivées de la résolvante (2 novembre 2026)

L'énergie E(mu,nu) est désormais prouvée positive et nulle exactement lorsque
mu=nu, pour des probabilités arbitraires. La preuve calcule une factorisation
du noyau exponentiel, justifie Fubini et identifie E à une intégrale de carré.
Elle contrôle aussi les différences de potentiels et de gradients faibles.

Les identités u'=G-u et u''=u-p sont démontrées avec de vrais tests lisses
compacts et des intégrations par parties. Le théorème concret
`scalarCenteredLaw_exists_resolvent_density_curve` conserve la courbe et la
densité déjà construites depuis les hypothèses originales, puis prouve ces
deux dérivées faibles et leur régularité L2 à chaque temps positif. Aucun
moment ni densité initiale n'est ajouté.

Une estimation du terme spatial attendu dans la dérivée de l'énergie est
également prouvée, avec coefficient a seulement mesurable et borné. Son
identification à une dérivée en temps reste à démontrer à partir des équations
faibles. **Le point 4 reste partiel** : l'unicité, la convergence de la suite
entière et l'identification à la diffusion scalaire cible ne sont pas encore
obtenues. La construction de cette diffusion reste ouverte au point 2.

Validation : neuf modules et 50 déclarations enregistrées, compilation
complète réussie (4 565 tâches), 2 640 signatures et 2 984 commandes d'audit
des axiomes. Seuls les trois axiomes standards apparaissent ; aucun marqueur
de preuve admise dans les 657 sources contrôlées. Voir le programme de
référence pour les obligations précises et les journaux `/tmp/lsv-energy-spatial-*`.

## Étape précédente — L2 jusqu'à zéro et résolvante scalaire (2 novembre 2026)

`scalarCenteredLaw_exists_L2_density_curve` prolonge la construction scalaire
existante : la même densité p et le flux a p appartiennent à L2 sur
(0,T) × R, en conservant la courbe, la trace initiale, la sous-suite commune
et l'équation intégrée. Le budget découle de la masse un et de la borne
1 + C (1 + t^(-1/2)), intégrable jusqu'à zéro. Aucun moment ou densité
de la probabilité initiale n'est ajouté.

Les modules `ScalarResolvent*` construisent le noyau K(x)=exp(-|x|)/2 et
prouvent son identité de Green par calcul des deux termes de bord à zéro.
Pour toute probabilité μ, son potentiel u=K*μ est continu, intégrable de
masse un, dans L2, et résout (1-d²/dx²)u=μ au sens des distributions.
Ce potentiel détermine μ, même lorsque μ est singulière. Le couplage par
le noyau est continu pour la convergence étroite ; l'expression quadratique
associée à deux courbes ayant la même loi initiale tend donc vers zéro.

**Le point 4 reste partiel.** La positivité et les contrôles spatiaux de
l'énergie, absents lors de ce checkpoint, sont maintenant démontrés dans le
bloc suivant. Son évolution temporelle, l'unicité de la courbe et son
identification avec la solution de l'EDS cible restent ouvertes.
La construction de cette EDS et la convergence de la suite entière restent
à fermer. Le critère de clôture du programme est inchangé.

Validation : six modules, 35 déclarations enregistrées, compilation complète
réussie (4 553 tâches), 2 590 signatures et 2 934 contrôles d'axiomes.
Seuls `propext`, `Classical.choice` et `Quot.sound` apparaissent ; aucun
marqueur de preuve admise dans les 648 sources contrôlées. Les journaux
sont `/tmp/lsv-resolvent-full-build.log`, `/tmp/lsv-resolvent-signatures.log`,
`/tmp/lsv-resolvent-axioms.log` et `/tmp/lsv-resolvent-source-audit.log`.

## Étape précédente — densité scalaire et équation à chaque temps (2 novembre 2026)

La tension uniforme sur [0,T] est fermée sans aucun moment initial.
`OriginalLSVCoefficientValues.scalarCenteredLaw_exists_integrated_density_curve`
construit une courbe de probabilités étroitement continue, une seule sous-suite
des q_n et un représentant borélien de sa densité aux temps positifs. Chaque
tranche positive a masse un et satisfait une borne de la forme
1 + C (1 + (1/t)^(1/2)), déduite des scores uniformes. Les intégrales de chaque
test continu borné convergent uniformément en temps. La trace initiale est
la projection prix de la probabilité initiale ; l'équation scalaire originale
est vérifiée sous forme intégrée entre 0 et chaque t de [0,T].

La preuve part des coefficients originaux, de leurs deux dérivées spatiales
faibles de H1 et de la probabilité initiale. La continuité des représentants
spatiaux est celle déjà prévue dans H1. Aucun moment, solution, score,
convergence ou équation limite n'est ajouté aux prémisses finales.
Les résultats intermédiaires sont décrits dans le
[programme de référence](../../WHOLE_SPACE_COMPLETION_STATUS.md).

Validation de ce prolongement : six modules et quinze déclarations
enregistrées ; compilation complète réussie (4 546 tâches), 2 555 signatures
vérifiées et 2 899 contrôles d'axiomes, avec les seuls axiomes standards
`propext`, `Classical.choice` et `Quot.sound`, sans `sorryAx`. Aucun marqueur
de preuve admise dans les 642 sources contrôlées. Journaux :
`/tmp/lsv-density-time-full-build.log`, `/tmp/lsv-density-time-signatures.log`,
`/tmp/lsv-density-time-axioms.log` et `/tmp/lsv-density-time-source-audit.log`.

**Le point 4 entier reste partiel.** L'identification de cette courbe avec la
loi de la diffusion scalaire cible exige encore de fermer le point 2.
Ni l'unicité de la limite, ni la convergence de la suite entière, ni la
stricte positivité de la densité ne sont encore affirmées par ce raccordement.

## Étape précédente — tension scalaire uniforme sur [0,T] (2 novembre 2026)

La sous-étape de tension du point 4 est fermée pour les lois q_n concrètes.
`OriginalLSVCoefficientValues.scalarCenteredLaw_uniform_tail` démontre :
pour tout epsilon > 0, il existe R > 0 tel que, pour tout n et tout
t dans [0,T], la masse de {|x| > R} est au plus epsilon.
`scalarCenteredLaw_isTight` fournit le prédicat standard de mathlib pour
la famille indexée conjointement par n et t ;
`scalarCenteredLaw_uniform_tail_tendsto` donne la convergence vers zéro
du supremum des queues quand R tend vers l'infini.

La probabilité initiale est quelconque : aucun moment, densité ou support
compact n'est demandé. Le rayon dépend de cette probabilité fixée, du
paramètre initial fixé et de la tolérance, mais pas de n ni de t.
La preuve utilise des coupures lisses dont les deux dérivées décroissent
avec le rayon, l'équation scalaire effective et la convergence étroite des
lois initiales. Les indices restants sont traités par le support dans les
cellules centrées. Aucun moment polynomial initial n'est introduit.

Trois modules, quinze déclarations nouvelles. Compilation complète réussie
(4 489 tâches), contrôle des signatures et audit de 2 855 déclarations :
seuls `propext`, `Classical.choice` et `Quot.sound`, sans `sorryAx`.
Le contrôle des 627 fichiers sources LSV ne trouve aucun marqueur de preuve
admise hors commentaires et chaînes.
Journaux : `/tmp/lsv-tight-full-build.log`, `/tmp/lsv-tight-signatures.log`,
`/tmp/lsv-tight-axioms.log`.

Ce checkpoint de tension est désormais prolongé par la construction de la
courbe limite et son équation décrites plus haut. **Le point 4 reste partiel** :
l'identification avec la diffusion scalaire cible du point 2 reste à démontrer. La tension des lois à chaque temps,
uniforme sur [0,T], n'est pas une assertion de tension de lois de trajectoires.
Voir le [programme de référence](../../WHOLE_SPACE_COMPLETION_STATUS.md).

## Étape précédente — existence périodique concrète (2 novembre 2026)

Le premier des deux raccordements du point 4 est fermé.
`OriginalLSVCoefficientValues.original_periodic_calibrated_law` construit
la solution non linéaire sur chaque tore depuis les coefficients et la loi
initiale originaux : systèmes résolus, limite forte commune, identification
des flux, équation faible, courbe continue de probabilités, trace initiale
et marginale q_n exacte à tous les temps.

Les preuves de `LSV/Classical/` adaptent la construction existante aux jets
de q_n et à l'équation sur [0,T]. Elles ne supposent pas d'extension C∞ en
temps. La variance reste dépendante du prix, sans dérivée originale de rho
en x ni de b ajoutée. Les constantes de cette existence sont propres au
tore fixé ; leur uniformité en n ne découle pas de ce résultat.

Les lois recentrées ont exactement la marginale `scalarCenteredLaw` et la
trace `initialCenteredLaw`. Un contrôle temporel uniforme contre tout test
lisse compact sur R est maintenant démontré pour les q_n sur les tores
suffisamment grands, sans ajouter de moment initial.

**Le second raccordement reste ouvert** : tension et compacité de la famille
scalaire sur R, équation limite et identification avec la cible du point 2.
L'existence périodique ne remplace pas cette preuve. Le portage de la chaîne
d'entropie/dissipation faible du point 8 reste également distinct.

Validation : 88 modules ajoutés ou spécialisés, 334 déclarations enregistrées.
Une grande partie réapplique les preuves existantes à la nouvelle interface ;
ce nombre ne mesure pas la part du théorème global démontrée.
Compilation complète réussie (4 485 tâches), signatures contrôlées et audit
de 2 840 déclarations : seuls `propext`, `Classical.choice` et `Quot.sound`,
sans `sorryAx`. Aucun marqueur de preuve admise dans les sources LSV.
Journaux : `/tmp/lsv-classical-complete-build.log`,
`/tmp/lsv-classical-complete-signatures.log`,
`/tmp/lsv-classical-complete-axioms.log`.
Voir le [bilan détaillé](../../WHOLE_SPACE_COMPLETION_STATUS.md) pour les limites
exactes de cette étape.

## Étape précédente — raccordement des systèmes finis (1er novembre 2026)

Les coefficients et la loi initiale originaux produisent maintenant les
**grilles non linéaires concrètes**, avec le même q_n que celui construit et
estimé précédemment. L'interface `ClassicalPeriodicScalarCurve` utilise les
jets spatiaux et les dérivées temporelles unilatérales sur [0,T]. Elle
n'exige aucune extension C∞ en temps.

`OriginalLSVCoefficientValues.original_finite_grid_with_uniform_scores`
assemble les vrais zéros non linéaires, l'entropie discrète, la marginale
exacte et le score des états. La constante du score est indépendante de n,
de la loi initiale et des paramètres de discrétisation. Les bornes des
coefficients moyennés et des sources prix, également démontrées, sont
uniformes en maillage sur chaque tore fixé.

Les lois scalaires recentrées sur R sont définies et étroitement continues.
Leur loi initiale est la marginale de la loi jointe concrète et converge
vers la marginale prix de la loi initiale originale.

**Le point 4 entier reste partiel.** La convergence aux temps positifs vers
la cible scalaire sur R n'est pas prouvée : la construction et la stabilité
de cette cible (point 2) restent ouvertes. Les théorèmes de limite non
linéaire en temps continu restent aussi à porter de l'ancienne interface
vers la nouvelle. La construction des grilles ne remplace pas ce passage.

Neuf modules, 836 lignes et 49 déclarations enregistrées. Compilation
complète réussie (4 397 tâches), signatures contrôlées et audit des 2 506
déclarations : seuls les axiomes usuels `propext`, `Classical.choice` et
`Quot.sound`, sans `sorryAx`. Voir le
[bilan détaillé](../../WHOLE_SPACE_COMPLETION_STATUS.md) pour les obligations et
les journaux de vérification.

## Étape précédente — q_n positifs et scores uniformes effectifs (1er novembre 2026)

La densité scalaire de chaque approximation est maintenant construite avec :

- identification à la loi à chaque temps et à la densité d'occupation ;
- donnée initiale gaussienne exacte, masse un et stricte positivité ;
- toutes les dérivées spatiales, y compris sur les raccords périodiques ;
- équation temporelle des jets, intégration et dérivées unilatérales aux bords ;
- estimations du score de tout ordre p>0, avec C_p(1+t^(-p/2)), indépendantes
  de l'indice d'approximation et de la loi initiale.

Les objets concrets sont `OriginalLSVCoefficientValues.scalarClassicalDensity`
et `scalarClassicalDensity_uniform_scores`. Le second théorème ne reçoit
aucune solution scalaire ni aucun budget de score en hypothèse.
L'identité du score est celle de la dérivée logarithmique spatiale de la
même densité (`ClassicalPeriodicScalarDensity.score_slice`).

**Le point 4 entier reste partiel.** L'ancien type d'entrée des théorèmes non
linéaires impose une extension C∞ globale en temps. La nouvelle construction
ne suppose pas cette extension : les scores ont été adaptés aux jets construits,
mais l'entrée des systèmes non linéaires doit encore l'être. L'identification
avec la cible scalaire sur la droite, dépendance du point 2, reste aussi ouverte.
Un prolongement par projection temporelle n'est pas une extension lisse.

Validation : 20 modules nouveaux, 1 679 lignes, 75 déclarations enregistrées.
Compilation complète réussie (4 388 tâches), contrôle des signatures et audit
de 2 457 déclarations. Axiomes rencontrés : `propext`, `Classical.choice`,
`Quot.sound` seulement ; aucun `sorryAx`. Le contrôle des sources ne trouve
aucun `sorry`, `admit`, `axiom` ou `opaque` hors commentaires.

Voir le [bilan détaillé](../../WHOLE_SPACE_COMPLETION_STATUS.md) pour la chaîne de
preuves et les raccordements qui restent à établir.

## Étape précédente — régularité faible à tout ordre (31 octobre 2026)

La montée en régularité faible est fermée sur chaque tore fixé. Pour la même
densité scalaire q_n effectivement construite, toutes les dérivées spatiales
et toutes les suites finies de dérivations mixtes en temps et en espace sont
construites dans L2. L’équation scalaire identifie leurs dérivées temporelles.

`OriginalScalarAllOrdersFamily.scalarDensity_all_mixed_orders` applique ce
résultat aux coefficients et à la loi initiale originaux, sans supposer de
solution ni de régularité de q_n. La récurrence spatiale contrôle le reste de
Leibniz avec les seuls ordres déjà connus. La fermeture temporelle utilise
les dérivées des coefficients lissés, sans ajouter de condition sur les
coefficients originaux Borel en temps.

Les constantes peuvent dépendre du tore et de l’ordre. Il reste à construire
le représentant classique avec ses traces, prouver sa stricte positivité,
assembler `SmoothPeriodicScalarCurve`, appliquer les scores uniformes et
identifier la limite scalaire cible. **Le point 4 entier reste partiel.**

Neuf modules, 949 lignes et 63 déclarations supplémentaires enregistrées
pour contrôle. La compilation complète passe (4 356 tâches). Voir le
[bilan détaillé](../../WHOLE_SPACE_COMPLETION_STATUS.md) pour la portée et les journaux.
Les signatures sont vérifiées et les 2 333 déclarations de l’audit ne
dépendent que des axiomes usuels de Lean (`propext`, `Classical.choice`,
`Quot.sound`), sans `sorryAx` ni nouvel axiome mathématique.

## Étape précédente — régularité parabolique H2 effective (30 octobre 2026)

La sous-étape suivante est fermée sur chaque tore fixé : pour la même densité
scalaire effectivement construite, q_n, ∂x q_n, ∂xx q_n et ∂t q_n sont dans
L2 du cylindre. `OriginalScalarH2Family.scalarDensity_parabolic_H2` applique
ce résultat aux coefficients et à la loi initiale originaux ; il ne prend
aucune solution, régularité ou convergence comme hypothèse supplémentaire.

`ScalarWeakConvolution` justifie la commutation entre convolution et dérivée
faible en utilisant une famille dénombrable de points spatiaux, puis la continuité. `ScalarDifferentiatedErrorBudget`
et `ScalarSecondEnergy` contrôlent le défaut différentié et les données initiales,
indépendamment du rayon de lissage. `ScalarConstructedH2` construit la seconde
dérivée faible par le dual quadratique. Enfin, `ScalarCompactFluxRecovery`
et `ScalarSmoothedTimeTests` permettent à `ScalarConstructedTimeDerivative`
de prouver l’équation pour tous les tests lisses périodiques en espace et
nuls aux deux extrémités temporelles, puis d’identifier ∂t q_n dans L2.
Le passage des tests séparables aux tests généraux est donc démontré.

Les constantes restent celles d’un tore fixé et peuvent dépendre de n.
La régularité classique, la stricte positivité, l’objet `SmoothPeriodicScalarCurve`,
l’application des scores uniformes et l’identification de la cible restent
ouverts. **Le point 4 complet n’est pas fermé.**

Validation : compilation complète (4 347 tâches), contrôle des signatures
et audit de 2 270 déclarations. Seuls `propext`, `Classical.choice` et
`Quot.sound` apparaissent dans les dépendances ; aucun `sorryAx` ni axiome
mathématique ajouté.

## Étape précédente — régularité H1 scalaire effective (30 octobre 2026)

La sous-étape d’énergie parabolique et de retrait du lissage est fermée.
`ScalarUniformParabolicEnergy` contrôle les gradients des régularisées,
uniformément en leur rayon sur chaque tore fixé, depuis les données primitives.
Le défaut de flux de premier ordre est estimé, et non supprimé.
`ScalarConstructedH1` retire ensuite le lissage contre tous les tests et
construit une dérivée faible L2 de la même densité scalaire sélectionnée.
`ScalarH1Flux` donne la règle de produit et la régularité H1 du flux a_n q_n.
`OriginalScalarH1Family.scalarDensity_H1` applique le résultat à la famille
concrète issue des coefficients et de la loi initiale originaux.

Les constantes de ce bloc peuvent dépendre de n. La régularité classique et
la stricte positivité de q_n, l’assemblage de `SmoothPeriodicScalarCurve`,
l’application des scores uniformes et l’identification de la cible restent
à établir. **Le point 4 n’est donc pas encore fermé dans son ensemble.**

## Étape précédente — régularisation scalaire et commutateur contrôlé (30 octobre 2026)

La sous-étape de régularisation spatiale du point 4 est fermée. Depuis la loi
scalaire effectivement construite, `OriginalScalarRegularization` produit des
densités gaussiennes lisses en espace, strictement positives et de masse un.
Leur équation en temps et leur donnée initiale sont démontrées, avec le vrai
flux convolué. Le défaut entre ce flux et a_n fois la densité régularisée
est borné en L1 par C√ε, uniformément en n, depuis les hypothèses originales
sur les dérivées faibles de a. ε est ici la variance du lissage spatial.
Les régularisées retrouvent la même loi scalaire contre tout test continu.

Cela ne ferme pas encore le point 4 : la régularité et la stricte positivité
de q_n elle-même ne découlent pas de celles des régularisées. Il reste à
prouver les estimations paraboliques qui permettent de retirer le lissage,
puis à construire `SmoothPeriodicScalarCurve`. Voir le programme de référence.

## Étape précédente — densité scalaire faible effectivement construite (30 octobre 2026)

`OriginalScalarWeakFamily` fournit désormais la courbe scalaire et sa densité
pour chaque approximation originale : convergence forte de la marginale,
masse un, mesure d’occupation, équation de Fokker–Planck, trace initiale,
dérivées faibles de q et aq et énergie de Fisher finie. Les moments ont un
module temporel contrôlé par a_max et les dérivées du test.

La loi, la densité, les flux et les dérivées concernent une même construction.
La régularité classique et la stricte positivité restent à établir ; la borne
de Fisher de ce bloc n’est pas uniforme en n. Les points 2 et 4 ne sont donc
pas déclarés clos. Voir le programme de référence pour les obligations précises.

## État antérieur — construction scalaire faible et scores uniformes (28 octobre 2026)

Sept nouveaux modules construisent le noyau gaussien périodisé et sa convolution
contre une loi initiale jointe arbitraire. La densité obtenue est C∞, strictement
positive, périodique et de masse un. Sa marginale prix est identifiée exactement.
`OriginalLSVCoefficientValues.initialData` assemble cette densité et les cinq
coefficients approchés sur le même tore, avec une variance de régularisation
explicite qui tend vers zéro et respecte le budget gaussien du livre.
Aucune indépendance des coordonnées de la loi initiale n'est supposée.
Les cinq coefficients et la densité utilisent le même passage des coordonnées
centrées du livre au rectangle [0,Lx]×[0,Ly] de la construction de Fourier.

Pour toute courbe scalaire lisse compatible, la dérivation temporelle des
moments du score est maintenant justifiée, et les estimations uniformes
C_p(1+t^(-p/2)) sont démontrées pour chaque p>0 et 0<t≤T. Les constantes ne
dépendent ni de la période, ni de T, ni de la densité ou du score initial.
Elles sont raccordées aux coefficients approchés concrets, y compris après
translation des coordonnées. Voir `ScalarScoreAllMoments` et
`OriginalScalarScoreBudget`.

Pour le point 2, `OriginalScalarLipschitz` et `ScalarCoefficientStability`
établissent les bornes de Lipschitz de a, -a/2 et sqrt(a), ainsi que les
erreurs quadratiques des coefficients, depuis les hypothèses originales.
`ScalarWeakConstruction` et `OriginalScalarWeakInput` produisent maintenant
une courbe scalaire faible pour chaque approximation concrète : continuité,
équation et loi initiale gaussienne périodisée. La preuve réutilise la
construction sur le tore avec une marginale auxiliaire explicitement constante ;
la solution recherchée n’est pas une hypothèse.
**Il reste à prouver la régularité et la positivité classiques de ces courbes,
et à construire la diffusion scalaire cible sur R.**
La stabilité des processus ne découle pas des seuls contrôles de coefficients.
Les points 2 et 4 demeurent partiels. Les scores sont prouvés pour une courbe
classique compatible ; leur application aux nouvelles solutions faibles
attend précisément cette régularité et cette positivité.

Validation du complément scalaire : compilation complète (4 305 tâches),
contrôle des signatures et des axiomes de 2 009 déclarations réussis.
Aucun `sorryAx` ni axiome analytique ajouté : seuls `propext`,
`Classical.choice` et `Quot.sound` apparaissent. Les treize nouveaux modules
contiennent 48 théorèmes, 15 définitions et une structure de données primitives.

Quatre modules supplémentaires ferment maintenant ce raccordement initial :
`PeriodicGaussianTestIdentity`, `PeriodicGaussianLawIdentity`,
`ConcreteInitialGaussianBudget` et `GaussianInitialNarrowConvergence`.
L'égalité de la mesure définie par la densité avec `gaussianMollifiedTorusLaw`
est démontrée pour tous les tests joints ; elle ne reste plus une hypothèse
pour cette initialisation. La borne gaussienne initiale est transférée à
`OriginalLSVCoefficientValues.initialData`, avec constante indépendante de n.
Les lois recentrées de cette même famille convergent étroitement vers la loi
initiale originale, sans hypothèse de moment pour cette convergence.

Le raccordement au budget de la densité d'occupation utilise désormais la
formule de la densité initiale, et non une égalité de mesures à fournir.
Il conserve cependant les entrées existantes `SmoothPeriodicScalarCurve`
et `StrongDensityLimit` ; il ne construit pas encore la courbe scalaire classique.
Le théorème global d'existence reste incomplet.

Validation de l’étape des lois initiales : compilation complète (4290 tâches), contrôle des
signatures et contrôle des axiomes de 1945 déclarations réussis. Les seuls
axiomes présents sont `propext`, `Classical.choice` et `Quot.sound`.

Le test exponentiel est maintenant déduit de la loi construite, et la borne
gaussienne est raccordée à sa densité d’occupation, avec des constantes
indépendantes des périodes ; elles dépendent du moment gaussien de la loi initiale.
La dérive périodique, la diffusion du facteur et le coefficient local sont
maintenant construits explicitement depuis les coefficients originaux.
Leurs bornes communes, les dérivées spatiales requises de la diffusion et
du coefficient local, et les convergences correspondantes sont démontrées.
Pour le coefficient local, un majorant mesurable de l'erreur sur chaque
compact spatial a une norme L2 en temps qui tend vers zéro.

La dépendance du coefficient local en temps reste seulement borélienne.
Aucune dérivée de la dérive du facteur n'est supposée, et aucune borne
inférieure uniforme de la diffusion originale n'est ajoutée.
La construction en trois variables de ell(t,x,y) et rho(t,x,y) est désormais
démontrée : convolution, coupures et double périodisation, bornes communes,
convergences presque partout et locales L1. Les dérivées autorisées sont
les deux dérivées spatiales de ell et seulement la dérivée en y de rho.
V_n = exp(ell_n) est positif ; V_n et son inverse ont des enveloppes G0
communes. Les bornes inférieures sur chaque tore sont des conclusions,
et peuvent dépendre de l'indice.

`OriginalLSVCoefficientValues.periodicCoefficients` assemble les cinq
approximations dans le type `PeriodicLSVCoefficients` déjà utilisé par
la construction de Fourier. Son entrée contient uniquement les valeurs
et bornes primitives des coefficients originaux, aucune solution.
Les budgets de dérivées sont démontrés séparément sous les hypothèses
de dérivées faibles originales. La famille utilise, pour ell, une coupure
après convolution, variante justifiée de l'ordre choisi dans le livre.

La densité initiale est maintenant construite, avec masse, marginale,
identification à la loi projetée, budget gaussien uniforme et convergence
étroite vérifiés. Les scores uniformes en temps sont désormais démontrés pour toute courbe
compatible ; leur application à la courbe faible construite attend sa
régularité et sa positivité classiques. Les conclusions stochastiques globales demeurent ouvertes.
L'erreur scalaire des coefficients ci-dessus ne prouve
pas encore la stabilité de solutions de l'EDS scalaire. Le choix spécial d'une
approximation conservant l'indépendance en x n'est pas inclus ici.

**Le théorème complet sur l’espace entier reste ouvert dans Lean.**
Voir [le programme de référence et les prémisses encore à construire](../../WHOLE_SPACE_COMPLETION_STATUS.md).
Ce bilan remplace les mentions contradictoires des checkpoints historiques
ci-dessous.

Latest checkpoint: [actual exponential entropy and BV entry](ACTUAL_EXPONENTIAL_BV_ENTRY_STATUS.md).

Latest checkpoint: [finite entropy coercivity](FINITE_ENTROPY_COERCIVITY_STATUS.md).

## État courant — représentant BV et trace finale effectifs (27 octobre 2026)

`actual_entropy_BV_and_trace` construit maintenant un représentant continu
à droite et localement BV de l'entropie de la MÊME densité limite, avec
l'inégalité de dissipation entre toutes les paires de temps intérieurs et
une trace finale finie. Sa borne inférieure et toutes les intégrabilités
sont dérivées des approximations et de leurs limites déjà construites.
Voir [l'état précis](ACTUAL_ENTROPY_BV_TRACES_STATUS.md).

Ce résultat concerne le tore auxiliaire lisse fixé. Le raccordement aux
estimations uniformes des hypothèses originales, les tores croissants et
la reconstruction stochastique restent ouverts. Les checkpoints antérieurs
ci-dessous sont historiques lorsque leur état diffère de celui-ci.

## État courant — entropie avec tous les tests temporels (26 octobre 2026)

Le théorème `actual_entropy_dissipation_all_time_tests` ferme désormais le
raccordement de la dissipation à l'inégalité d'entropie sur le tore auxiliaire
lisse fixé. Une seule paire de dérivées faibles du flux calibré et de la même
densité est construite AVANT le choix de tout test temporel. Le résultat vaut
pour tout test lisse compactement supporté dans (0,T) et non négatif, même
lorsqu'il s'annule. Toutes les intégrabilités pondérées et les anciennes
prémisses hQ/hdual du raccordement effectif sont démontrées.

Voir [l'état détaillé](ACTUAL_ALL_TEMPORAL_ENTROPY_DISSIPATION_STATUS.md).
L'instanciation BV, les estimations et limites sur les tores croissants et le
théorème stochastique complet restent ouverts. Les sections ci-dessous sont
des checkpoints historiques, supersédés par cet état lorsqu'ils indiquent
que le raccordement temporel sur le tore fixé reste ouvert.

## Dernier état vérifié — 26 octobre 2026

Le passage à la limite de la composante prix centrée et l'assemblage de la
**dissipation totale non pondérée en temps sur le tore fixé** sont vérifiés.
Le théorème `actual_total_dissipation_passage` construit les dérivées faibles
du flux calibré et de la même densité, identifie l'énergie totale et prouve
sa borne par la limite inférieure des énergies des systèmes résolus.
Aucune convergence des gradients ou des énergies n'est ajoutée en hypothèse.

Voir [l'état précis](ACTUAL_CENTERED_PRICE_TOTAL_DISSIPATION_STATUS.md).
Le raccordement aux tests temporels arbitraires dans l'inégalité d'entropie,
la limite sur les tores croissants et le théorème stochastique complet restent
ouverts. Les sections plus anciennes ci-dessous décrivent des checkpoints
historiques et ne remplacent pas cet état courant.

# LSV — entropie statique, dérivation temporelle et outils de passage faible

Référence : livre anglais, édition Zenodo 0.21, chapitre « Conditional entropy
and weighted estimates », source `output/lsv-book-zenodo/chapters/05-entropy.tex`,
labels `eq:entropy-notations`, `eq:conditional-derivatives`, `eq:HG`,
`prop:entropy` et calcul des trois flux dans sa preuve.


## Existence des systèmes finis de Fourier et de la grille temporelle (étape 16)

L'étape topologique est désormais fermée. Les cinq modules nécessaires à
Brouwer proviennent du dépôt MIT
https://github.com/harfe/fixed-point-theorems-lean4, commit
`93a3eed3364281a9dbf9652bb52356a8db65057c`. Leurs sources sont conservées
sans modification dans `FixedPointTheorems/`, avec licence et provenance dans
`third_party/fixed-point-theorems/`. Elles compilent avec NOTRE Lean 4.34.0 et
notre Mathlib inchangée. L'audit du noyau de Brouwer et des résultats LSV qui
l'utilisent ne contient que propext, Classical.choice et Quot.sound.
Il ne s'agit pas d'un principe de point fixe ajouté comme axiome.

`finite_outward_sphere_zero` prouve le lemme de zéro depuis cette preuve.
`finite_periodic_step_exists` l'applique au résidu LSV réellement construit ;
`finite_periodic_step_entropy` prouve l'inégalité d'entropie de chaque zéro,
avec la vraie énergie H⁴ et la dissipation réelle.

Les modes sin/cos de fréquences x dans [-m,m], et y dans [1,m], sont maintenant
construits. Leur lissité, périodicité et moyenne nulle en y sont démontrées.
Une base algébrique du vrai espace qu'ils engendrent décharge l'indépendance :
aucune hypothèse d'indépendance de Fourier ne reste à fournir.
`finite_fourier_weak_step_exists` donne un zéro et l'équation faible intégrée
contre TOUS les tests de cet espace, avec le vrai appariement de dérivées H⁴.
L'exhaustion des modes non scalaires est maintenant démontrée dans
`RealFourierExhaustion.lean`. La densité des polynômes trigonométriques et
la convergence des projections restent à raccorder.

`PeriodicScalarGrid` expose les entrées indépendantes de la grille scalaire.
Ses données ne contiennent aucune densité jointe à temps positif, zéro,
estimation d'entropie ou hypothèse de compacité. À partir d'elles,
`finite_periodic_grid_exists` construit par induction dépendante toute la
suite FINIE de densités positives et lisses. Chaque marginale et chaque masse
un sont identifiées à tout temps de grille. Chaque transition conserve le zéro
du système et l'inégalité entropique obtenue avec le même candidat.

**Portée :** le schéma fini existe, mais la grille scalaire doit encore être
construite depuis le modèle local. Le passage interne vers l'EDP périodique,
les estimations uniformes, l'exhaustion de Fourier, la compacité à tores
croissants et la reconstruction probabiliste restent nécessaires au théorème
complet d'existence faible. L'audit actuel couvre 605 théorèmes LSV et quatre
résultats racines du fournisseur ; le livre n'a pas été modifié.

## Sources uniformes, pénalisation H⁴ et sphère de sortie (étape 15)

`exponential_sources_uniform` construit maintenant une constante G qui borne
la source entropique pour TOUS les potentiels lisses périodiques. Elle dépend
des coefficients et du marginal scalaire fixé, et non du candidat p[z] ni du
nombre de modes. Les bornes compactes de V, V⁻¹, k, d, ellX, a et du champ
scalaire sont construites dans la preuve. K est contrôlé par le produit des
bornes de V et V⁻¹ ; la vraie moyenne n est contrôlée par celle de ellX.
La source de covariance est bornée grâce au marginal calibré exact.

`FiniteH4Penalty` construit les vraies dérivées partielles itérées jusqu'à
l'ordre total quatre, leurs intégrales de Gram et la pénalisation matricielle.
La formule radiale est exactement kappa*H4Energy(z). La continuité et la
linéarité de cette pénalisation sont prouvées à partir de ses expressions.
Elle n'est pas remplacée par une pénalisation des seuls coefficients.

`h4Energy_coercive_of_independent` construit la constante de coercivité
à partir de l'indépendance de la famille sur le rectangle : l'énergie nulle
implique l'annulation p.p., puis partout par continuité, et le minimum sur
la sphère des coefficients fournit une constante strictement positive.
`FiniteBasisIndependentOnRectangle` est une propriété de la discrétisation
choisie, à vérifier lors de l'instanciation de Fourier ; ce n'est pas une
nouvelle hypothèse sur les coefficients du modèle.

`penalizedFiniteResidual_outward_sphere` rassemble les preuves précédentes :
le vrai résidu pénalisé est continu et son appariement radial est strictement
positif sur une sphère de rayon construit. Aucun zéro ou point fixe n'est
supposé pour obtenir cette conclusion. L'existence d'un zéro reste une étape
topologique à démontrer. La recherche dans la Mathlib fixée n'a pas trouvé
Brouwer/Sperner topologique ; aucun axiome n'a été ajouté pour le remplacer.

La construction scalaire, l'instanciation/exhaustion de Fourier, les limites
et la reconstruction probabiliste restent ouvertes. La compilation et l'audit
actuels couvrent 573 théorèmes publics, pas le théorème complet d'existence.

## Construction du résidu fini et estimation entropique (étape 14)

La construction sur le tore est maintenant engagée à partir de
`PeriodicLSVCoefficients`, qui contient les seuls coefficients spatiaux,
leurs périodes, leur lissité et leurs positivités. Cette structure ne contient
aucune densité jointe, solution, formule de flux ou borne d'entropie.
Le marginal scalaire q reste un objet indépendant, à construire plus tard.

`expDensity` construit p[z]=q exp(z)/(∫exp(z)). Les preuves donnent sa
positivité, sa lissité, sa périodicité, son marginal exact et sa masse.
Le logarithme conditionnel vaut z−log(∫exp(z)), et l'invariance par ajout
d'un champ de x seul est démontrée. La dépendance continue en paramètres
finis est obtenue par intégration sur les vrais domaines compacts.
`finiteEntropyPotential` forme réellement la combinaison d'une famille finie
de tests lisses périodiques et préserve leur condition de moyenne nulle en y.

`expDensity_calibrated_flux` identifie le flux réel comme la densité
exponentielle de potentiel z+log(V). Les flux de prix et mixte des
`TorusLSVData` ainsi construits sont identifiés à ces expressions ; deux
intégrations par parties prouvent leur appariement avec l'opérateur réel.
`finiteWeakResidual_continuous` construit et prouve la continuité du vecteur
résiduel non linéaire ; elle n'est plus une prémisse extérieure.

`operator_marginal` ferme la marginale de l'opérateur. Le résidu annihile
les champs de x seul dès que le marginal satisfait le pas scalaire.
`finiteWeakResidual_radial_pairing` identifie ∑cᵢRᵢ(c) à l'appariement réel
du résidu avec z. `finiteWeakResidual_entropy_lower` en déduit la borne
radiale entropique, pour TOUT candidat c, sans supposer un zéro du système.
La minoration E+(∫q)log(Ly)≥0 est prouvée avec la mesure non normalisée.

**Ce qui n'est pas encore prouvé :** la majoration uniforme des sources sur
cette famille, l'assemblage de la pénalisation H⁴ et l'existence d'un zéro
par l'argument topologique ; puis les limites, la compacité et la
reconstruction probabiliste. Les tests Bᵢ sont une famille finie lisse
périodique ; l'exhaustion complète par Fourier reste à construire et vérifier.
Les objets q et le pas scalaire sont encore des entrées indépendantes :
aucun théorème complet d'existence périodique ou d'existence faible LSV
n'est revendiqué. Le livre reste inchangé.

## Flux effectifs et champs conditionnels (étape 13)

Le raccordement a progressé, mais **il n'est pas fermé pour toutes les classes
à partir des seules hypothèses primitives du livre**. Il faut distinguer deux
voies, dont les types Lean exposent les entrées.

- `ConditionalHolderConnection` remplace le budget auxiliaire V²p par les
  moments p|V|^h et q|S|^k, avec les vrais exposants conjugués h,k. Young et
  Fubini déduisent l'intégrabilité de A S, A=∫Vp. Les quotients scalaires
  locaux sont ensuite déduits de la positivité locale du seul marginal q.
  `actual_calibrated_flux_weak_from_holder` prouve les dérivées faibles de
  M et F=Vp/M par les règles locales de produit et quotient déjà établies.
  **Restent explicites** les budgets VD, Vx p et (Vx p+VD)/M. Ils ne sont
  pas déclarés conséquences des hypothèses primitives pour toutes les classes.
- `ActualWeakScoreFields` identifie les vraies moyennes m et n par leurs
  intégrales issues de la même p, avec positivité de V seulement p.p. La
  propriété D=0 sur {p=0} est déduite de la dérivation faible. L'identité
  centrée et l'égalité des énergies sont vérifiées aussi sur les zéros de p.
- `ActualRootConditionalField` identifie le vrai n dans la voie variationnelle
  générale. `actual_calibrated_root_with_identified_conditional_field` construit
  la dérivée faible de F et de sqrt(F), avec le centrage S+L−n où n est le
  quotient du vrai moment ∫V L p. Ses entrées n'incluent ni VD, ni V²p,
  ni dérivée faible de M, ni régularité d'un inverse de M. La borne duale et
  les moments exacts h,h' doivent encore être dérivés sur la limite construite.

Le passage fort des flux est aussi vérifié :
`Calibration.flux_L1_tendsto` part de p_n→p et V_n p_n→Vp dans L¹,
extrait dans la preuve les sous-suites communes des marginales et moments,
puis applique la conservation de masse. Les marginales q_n peuvent être nulles
hors des tores prolongés par zéro ; seule la marginale limite est positive p.p.
`MixedFluxConvergence` et `UnboundedMixedFluxConvergence` déduisent la convergence
du flux mixte, avec un moment |c_n|^(2s) sous la densité originale p_n pour
un s>1. La convergence non linéaire du flux n'est pas une prémisse.

La compilation et l'audit du noyau portent sur 477 théorèmes publics.
Cela ne certifie ni la construction de la suite jointe ni le théorème complet
d'existence. Aucun énoncé du livre n'a été modifié ou renforcé.

## Raccordements locaux et dissipation des racines (étape 12)

L’objectif actif est le théorème complet d’existence faible du livre. Ses
conditions de vérification sont conservées dans `EXISTENCE_TARGET.md`.
**Il n’est pas encore démontré de bout en bout dans Lean.**

Les nouvelles preuves ferment plusieurs raccordements analytiques :

- `local_weak_product` localise les règles par des coupures lisses construites.
  Les coefficients n’ont plus à être L¹ sur tout le plan.
- `local_weak_scalar_composition` traite les compositions C¹ à dérivée bornée
  pour des champs seulement localement intégrables et faiblement dérivables.
- `local_weak_quotient_weighted` prouve directement le quotient p/M avec
  seulement p/M, P/M et pDM/M² localement intégrables. Ni 1/M ni DM/M² ne
  doivent être faiblement dérivables ou intégrables séparément ; aucune
  borne inférieure sur M n’est ajoutée.
- `ScalarWeakBridge` prouve le relèvement et la descente des vraies dérivées
  faibles scalaires, par sections de tests, Fubini et un test tensoriel normalisé.
- `variance_moment_weak_derivative` et
  `actual_conditional_moment_weak_derivative` construisent M=(∫Vp)/q et sa
  dérivée M(m+n) depuis les mêmes p,D,V,Vx,q,S, sans la poser en hypothèse.
  `actual_conditional_moment_weak_from_budgets` déduit les quotients locaux
  nécessaires du budget V²p et du score qS², avec la borne LOCALE du marginal
  prescrit q. Ce résultat est auxiliaire : V²p et VD intégrables ne sont PAS
  imposés aux classes générales si leurs budgets ne les fournissent pas.
- `actual_calibrated_flux_integrable` et `actual_calibrated_flux_mass`
  dérivent la masse et l’intégrabilité du flux réel F=Vp/M par Fubini.
- `actual_calibrated_flux_weak_from_budgets` raccorde ensuite le vrai flux
  et sa dérivée sous les budgets explicites de ce théorème, incluant la
  dérivée pondérée du numérateur. Les formules centrées et leurs énergies
  sont vérifiées, y compris p=0. Ces budgets restent à instancier là où
  cette représentation est utilisée ; ils ne deviennent pas des hypothèses
  supplémentaires du théorème général d’existence.

Pour le passage général à la limite, la voie retenue est plus faible :
`actual_calibrated_root_from_moment_budgets` construit la dérivée faible de
sqrt(F) et identifie sa dissipation centrée directement depuis la borne
variationnelle. F est le flux effectif issu de p, et n sa vraie moyenne
conditionnelle. La source FL² est déduite des moments p w^h et
p |L|^(2h'), avec les exposants conjugués EXACTS h>1 et h'. Le moment de n²
est démontré par l’inégalité de variance et le marginal F=q. Aucune dérivée
faible de M, aucun moment V²p, aucun moment w² ni aucune régularité de
M^(-1/2) ne sont requis dans ce résultat général. Ceci évite de perdre les
plages des facteurs positifs ou des variances singulières.

`weak_root_chain_from_power_moment` inclut aussi r=2 lorsque le moment
Fisher correspondant est disponible. Cela permet la vraie règle faible de
la racine carrée ; cela n’élargit pas les plages de régularité de p annoncées
par le livre sans les moments nécessaires.

**Ce qu’il reste pour l’objectif complet :** construire les approximations
jointes, dériver leurs estimations depuis les hypothèses primitives,
formaliser la compacité et une sous-suite commune, instancier ces outils
sur la limite, puis reconstruire les processus, les mouvements browniens,
la calibration à tout instant et la vraie martingale. Les preuves des
étapes précédentes et leurs rapports restent conservés comme historiques.
Le livre n’a pas été modifié.

## Composition faible et règle de chaîne fermée (étape 10)

La composition régularisée est désormais déduite de la seule identité de
 dérivée faible de p, avec p,D intégrables et p non négative presque partout.
Le théorème `weak_regularized_root_chain` construit lui-même les mollifications :
aucune identité régularisée, suite d'approximants ou régularité de p n'est
fournie en hypothèse. Les noyaux sont lisses, positifs et de masse un ;
les convolutions de p et du dérivé signé D convergent fortement dans L¹.
La commutation de la dérivée faible et de la convolution est démontrée.

`weak_nonnegative_derivative_zero_set` prouve aussi D=0 sur {p=0}.
Cette propriété n'est donc pas une hypothèse supplémentaire du résultat final.

`weak_density_root_chain_closed` donne, pour 1<r<2, la véritable identité
faible de la racine, son appartenance à Lʳ et celle de son dérivé. Son entrée
quantitative est le moment r du gradient candidat ; les théorèmes
`weighted_dissipation_root_chain` et `centered_dissipation_root_chain`
le déduisent de la dissipation, du moment inverse exact β=r/(2−r) et,
pour la version centrée, du moment du champ de centrage déjà utilisé dans
le livre. Aucune borne inférieure uniforme sur le poids n'est demandée.
`factor_dissipation_root_chain_closed` construit à la fois la dérivée faible
de p et celle de sa racine depuis la borne duale du facteur et ses moments.

Les modules des étapes antérieures restent utilisés : `RootRegularization`,
`RootWeakLimit`, `RootGradientMoments`, `WeakConditionalFields`,
`CalibratedWeakDissipation`, `FactorRootConnection` et `SmoothRootChain`.
La prémisse hreg des anciens lemmes intermédiaires est déchargée par
`weak_regularized_root_chain` dans le théorème final.

**Portée précise :** cette étape ferme la composition spatiale faible et le
passage aux racines. Elle ne certifie pas le théorème complet d'existence LSV.
Restent notamment le raccordement simultané de p et F=wp par les règles de
produit/quotient faibles, l'assemblage temporel et des deux coordonnées depuis
un seul objet d'approximation, et la construction/reconstruction complète.
La plage de Heston reste un budget de moments vérifié ; son théorème complet
n'est pas annoncé comme formalisé. Le livre n'a pas été modifié.

## Identification de la dissipation en dérivées faibles (étape 8)

Les quatre nouveaux modules `WeakDissipation`, `WeightedWeakDerivative`,
`WeightedDistribution` et `SmoothWeakDerivative` prouvent le passage suivant :

    Q(φ) = -2 ∫ p ∂ᵥφ - ∫ c φ²,
    sup Q < ∞  ⇒  ∃ D ∈ L¹, ∫ D φ = -∫ p ∂ᵥφ,
    ∫ D²/c = sup Q,    D=0 là où c=0.

Les tests de la dernière formule sont **tous** les tests C∞ à support compact
sur R² ; ∂ᵥφ est la véritable dérivée de Fréchet dans la direction v.
L'intégrabilité de D et de D²/c est une conclusion formelle. Le cas c=0 est
inclus avec la convention du quotient nul. La preuve n'utilise aucune borne
inférieure positive sur c, aucune régularité de c, aucune dérivée faible de p
supposée au départ, ni un théorème de densité de tests posé en hypothèse.

Les données d'entrée sont p,c intégrables et c≥0 p.p., puis la borne duale.
Ce sont des propriétés des densités et poids limites, à déduire des estimations
de construction : il ne s'agit pas de nouvelles hypothèses sur a,V,η,b,ρ.
Le passage à L²(c dμ), le quotient des tests de norme nulle, Hahn–Banach,
Riesz et le caractère minimal de l'énergie sont tous prouvés ou issus de
théorèmes Mathlib, sans axiome analytique ajouté.

`entropy_L1_limit_with_weak_derivative` raccorde cette identification au
passage variationnel antérieur : la convergence duale est **déduite** des
convergences L¹ de p_n,c_n, les bornes des tests et de leurs dérivées sont
prouvées, et la finitude de l'énergie limite est déduite des inégalités
approchées. La conclusion contient D et ∫D²/c, et non un supremum non identifié.

`centered_weak_derivative_identification` traite aussi

    ∂ᵥp - R p,    énergie ∫ (D-Rp)²/c,

avec seulement Rp intégrable, sans dérivée de R. Pour le livre, R=S+m et
c=p/(aw) dans la direction x ; R=0 et c=p/η² dans la direction y.
Les identités algébriques avec aw p(f−m)² et η²p g² sont vérifiées, même
lorsque p=0.

**Limite précise :** le raccordement en un seul objet aux poids et champs
conditionnels issus de la construction LSV (notamment l'estimation de Rp)
reste à assembler. La règle de chaîne faible des racines, encore ouverte à cette étape historique,
est maintenant démontrée à l’étape 10 ci-dessus. Ni la construction des approximations,
ni leur compacité, ni le théorème global d'existence ne sont annoncés achevés.

## Étape temporelle : résultat établi et limite précise

`TimeEntropy.lean` prouve la véritable formule

    d/dt ∫ p log(p/q) = ∫ (∂t p) log(p/q),   q=∫p dy.

La dérivée de q est déduite par dérivation sous l’intégrale, et ses termes
s’annulent par calcul. `entropy_integration_by_parts` donne ensuite la formule
testée en temps, avec annulation des deux termes de bord. La majoration statique
se raccorde à l’opérateur LSV réel dans `classical_entropy_inequality`.
Aucune dérivée temporelle de V, a, η, b ou ρ n’est demandée. La densité C¹ en
temps est ici une hypothèse du **calcul auxiliaire classique uniquement**.
`SmoothEntropyCurve` est exprimée par des prolongements sur R pour ce calcul ;
aucun théorème de prolongement local ni de régularisation des solutions faibles
n’est revendiqué. Elle n’est pas imposée à la solution faible du livre.

`DiscreteEntropy.lean` prouve l’inégalité de convexité jointe de p log(p/q),
son intégration avec les deux marginales réelles (`torus_entropy_step`), puis
la sommation par parties et le test temporel discret. Cette voie ne suppose
aucune dérivée en temps de la densité discrète.

`WeakEntropyLimit.lean` prouve :

- la continuité des tests bornés sous convergence L¹, sans majorant commun ;
- la continuité des formes quadratiques duales sous convergence L¹ des coefficients ;
- la semi-continuité d’une énergie définie comme supremum de ces formes ;
- le transfert distributionnel de l’inégalité d’entropie **si les convergences
  nécessaires sont établies** (`entropy_test_limit`) ; les étapes entropie/sources
  sur le tore fixe sont désormais détaillées dans les modules ci-dessous ;
- le passage à une équation faible linéaire en ses flux, avec résidu tendant vers zéro.

## Convergence des entropies et sources : étape vérifiée

`EntropyVitali.lean` démontre d’abord la croissance sous-quadratique, puis la
croissance sous-puissance de x log x pour tout exposant m>1. La borne uniforme
sur ∫p_n^m implique **par une preuve Lean** l’intégrabilité uniforme des entropies
sur un cylindre de mesure finie. Vitali donne ensuite

    p_n log p_n → p log p dans L¹.

L’intégrabilité uniforme, un majorant commun, une borne L∞ des densités et une
borne L² de la densité limite ne sont pas des hypothèses ajoutées. Les zéros
de p sont permis. `entropy_vitali_Lp` couvre notamment m=7/4 ; la version L²
sert au passage interne sur le tore fixe du chapitre 6.

`ConditionalEntropyConvergence.lean` prouve la convergence L¹ de
p_n log(p_n/q_n) à partir des mêmes estimations et des bornes positives uniformes
de la marginale prescrite sur le cylindre considéré. Le terme p_n log q_n est
traité séparément ; on ne suppose pas la convergence des entropies conditionnelles.
Les fonctions q_n sont des arguments du lemme : l’égalité avec les marginales
est déjà prouvée dans la construction et n’est pas nécessaire pour ce lemme
analytique, qui est valable dans ce cadre plus général.

`NonlinearSources.lean` prouve sur le tore fixe :

- la stabilité L¹ des produits p_n a_n avec multiplicateurs variables uniformément
  bornés ; le majorant 2C|p| du second terme est construit dans la preuve ;
- les bornes des moyennes conditionnelles à partir des bornes primitives,
  notamment celles de M, du moment inverse, de K et de la moyenne inclinée n ;
- la convergence de k et d depuis les coefficients et leurs dérivées spatiales ;
- la convergence L¹ des intégrandes réelles de H, J et H_x depuis les convergences
  et les bornes de leurs champs constitutifs. Aucune convergence de H, J ou H_x
  n’est fournie comme prémisse.

`MarginalConvergence.lean` prouve la contraction L¹ par intégration spatiale,
le passage à la convergence L¹ en temps et l’extraction d’une sous-suite
presque partout pour les moments conditionnels depuis leur convergence L¹.

### Correspondance exacte des hypothèses analytiques

Ces lemmes prennent les **estimations de la suite** démontrées dans le livre :
convergence forte et presque partout des densités, borne de moment L^m,
convergence des coefficients et dérivées requises, bornes uniformes sur le
cylindre fixe et positivité de la marginale prescrite. Ils ne refont pas la
construction de cette suite depuis les hypothèses originales (H1)--(H5).
Les bornes sur M, K et n sont dérivables par les lemmes fournis ; l’instanciation
de tous ces lemmes en un unique objet « suite effectivement construite » reste
à faire. On ne prétend pas qu’un théorème final de construction ait été vérifié.

## Tores croissants : queues et poids non bornés désormais vérifiés

`WeightedProducts.lean` démontre le lemme du chapitre 6 sur **un espace mesuré
arbitraire, éventuellement de mesure infinie** :

    p_n→p en L¹ et p.p., h_n→h p.p., p_n≥0,
    sup_n ∫ |h_n|^s p_n ≤ C, s>1
       ⇒ h_n p_n→h p en L¹.

L’intégrabilité du produit limite et son moment sont prouvés par Fatou.
Le code construit la troncature max(-R,min(h,R)) et prouve le reste
C R^(1-s). Ni poids borné, ni moment d’ordre deux, ni majorant commun des
produits non bornés n’est demandé. Les intégrabilités indiquées dans les types
sont le sens non ambigu des « moments finis » du livre : une intégrale de
Bochner d’une fonction non intégrable vaudrait artificiellement zéro.

`SpatialEntropyTails.lean` prouve, séparément :

    (p log p)^+ ≤ ε p^m + K_ε p,  m>1,
    (p log p)^− ≤ Wp + exp(-W-1),
    ∫_{W>R} Wp ≤ C_4/R,
    ∫_{W>R} |p log p| ≤ ε C_m+(K_ε+1) C_4/R+∫_{W>R}exp(-W-1).

Pour W=1+x²+y², le code démontre l’intégrabilité de la référence gaussienne,
la mesure finie des sous-niveaux, et W²≤3(1+x⁴+y⁴). La référence gaussienne est
une fonction de comparaison fixe ; **elle n’est pas une hypothèse de moment
gaussien du modèle**. Le cas prix W=1+x² est également traité.

`GlobalL1Exhaustion.lean` justifie le passage local→global. Les queues de la
limite sont déduites par Fatou plutôt que supposées. Le terme de référence
intégrable disparaît aux extrémités des sous-niveaux par convergence dominée.

`GlobalEntropyConvergence.lean` assemble les étapes en un théorème global :

    global_entropy_L1
    book_cylinder_entropy_L1

Le second est formulé sur un temps de mesure finie ×R², avec les moments de
masse, de prix/facteur d’ordre quatre et de densité d’ordre m>1 du livre.
Il conclut p_n log p_n→p log p dans L¹ global. Les propriétés géométriques de W
et la référence sont démontrées pour ce cylindre. Le choix m=7/4 est permis ;
aucune borne globale L² ni minoration globale uniforme de q n’est utilisée.
La version scalaire et la déduction du m-moment de q depuis sa borne supérieure
et sa masse sont aussi prouvées.

`WholeSpaceSources.lean` applique le lemme de produits pondérés à H, H_x sous
la densité calibrée F_n=w_n p_n, et q_n K_n^r. Le moment de K requis est r*s,
avec s>1 : r+ζ suffit en choisissant s=(r+ζ)/r. Les poids ne sont plus supposés
uniformément bornés. Le terme temporel B^(1/h), h>1, converge dans L¹ sur un
intervalle fini à partir de la borne intégrale de B et de sa convergence p.p.
Le passage des intégrandes aux sources intégrées en espace est également prouvé.

`WeakEntropyIdentification.lean` démontre l’identité d’entropie conditionnelle
faible par Fubini, et la convergence en temps de la différence « entropie jointe
moins entropie marginale ». L’intégrabilité de p log q se déduit d’une croissance
quadratique de |log q| et du second moment du prix, sans minoration constante
positive de q sur R. La croissance de log q issue des estimations scalaires
reste à fournir par la construction scalaire, comme dans le livre.

### Ce qui est vérifié, et ce qui ne l’est pas encore

Ces résultats utilisent les **estimations déjà obtenues sur les approximations**
dans le livre : moments finis uniformes, convergence L¹ et p.p. des densités et
des poids. Les moments de poids et la convergence des moments conditionnels ne
sont pas des hypothèses nouvelles sur les coefficients originaux ; leur origine
reste la construction et les estimations antérieures. Les lemmes ne refont pas
cette construction depuis (H1)--(H5). Pour H_x, le type expose explicitement
le moment du poids a_n(L_n−n_n)² sous F_n : la déduction de ce moment depuis les
moments conditionnels de L_n devra être raccordée dans l’objet d’approximation.
Aucun résultat complet sur les solutions faibles LSV n’est revendiqué.

Restent à formaliser : la règle de chaîne faible pour les racines et son
raccordement aux poids LSV, la construction/compacité de la
suite, les estimations initiales et de coefficients qui alimentent ces lemmes,
et le raccordement de toutes ces étapes aux erreurs de discrétisation en temps.
Les queues spatiales de l’entropie et le lemme général de produits pondérés ne
font désormais plus partie de ces étapes ouvertes.

## Inégalité d’entropie raccordée aux mêmes données

Le nouveau théorème `LSV.TorusLSVData.centered_entropy_inequality` démontre

    <F(p), log(p/q)> + α D/8 ≤ (2H + J/2 + Hx/2)/α,

avec exactement les sources du livre et α=1−ρ*. Ses seules entrées sont les
mêmes données primitives `d`, une constante ρ*<1 et la borne |ρ|≤ρ*.
Aucune intégrabilité, estimation de centrage ou formule intégrée supplémentaire
n’est demandée. Le code prouve notamment K≥0 et q m²≤K∫wp(f−m)².
Les intégrales sont toujours les véritables intégrales de Lebesgue sur le tore.

`centered_entropy_inequality_price_independent` démontre le coefficient amélioré
α/4 lorsque V est indépendant de x. Plus généralement, le résultat
`centered_entropy_inequality_no_covariance` le démontre dès que L=n, ce qui
inclut certaines variances dépendant du prix. L’indépendance en x n’est donc
pas imposée au résultat général.

## Identité exacte sous-jacente

Le théorème est :

    LSV.TorusLSVData.centered_entropy_identity_expanded

Il prend **un seul argument**, `d : TorusLSVData`. Cet objet contient uniquement
les périodes et les coefficients primitifs p,V,ρ,a,η,b, avec leurs propriétés
spatiales de lissité, périodicité et positivité. Il ne contient ni q, ni M,
ni score, ni intégration par parties, ni formule de flux parmi ses hypothèses.

q, M, u, w, f, g, m, n et tous les champs du calcul sont construits par le code.
La régularité de M est démontrée, à tous les ordres, à partir de p et V par
intégration sur le facteur compact. Elle n'est pas une propriété fournie par
l'utilisateur.

Le résultat vérifie l'identité statique exacte :

    <F(p), log(p/q)>
      = ∫ p[-(A²+2ρAB+B²)/2 - Ak + Bd
             - aw(f-m)(L-n)/2]
        - (1/2) ∫ q(a_x+a+aS)m,

avec A=√(aw)(f-m), B=ηg, L=∂x log V,
k=ρη_y+ηρ_y+(ρη/2)∂y log V et d=b/η-η_y.

L'opérateur de gauche est affiché avec ses dérivées secondes dans le théorème
final. `operator_fokker_planck` vérifie qu'il est exactement

    (∂xx+∂x)(awp)/2 + ∂xy(ρη√(aw)p)
      + ∂yy(η²p)/2 - ∂y(bp).

**Il s'agit de l'identité statique lisse sur le tore.** La dérivation de
l'entropie en temps pour une solution d'EDP, le passage aux solutions faibles,
la compacité et le théorème d’existence ne sont pas certifiés par ces résultats.
L’inégalité statique complète sur le tore est désormais certifiée ; sa version
dynamique pour une solution faible reste à formaliser. La chaîne classique
en temps et les outils de transfert détaillés ci-dessus sont désormais vérifiés.

## Hypothèses : correspondance au livre

| Livre, calcul auxiliaire statique | `TorusLSVData` / preuve |
|---|---|
| Un tore fixe de périodes positives | Lx,Ly>0 ; relèvements périodiques sur R² |
| Densité lisse positive p et coefficients spatiaux lisses | `ContDiff R ∞` pour p,V,ρ,a,η,b |
| a=a(x), b=b(y), η=η(y) | Ces fonctions ont exactement ces domaines dans les données |
| V peut dépendre de x,y | V est une fonction arbitraire lisse périodique sur R² |
| p,a,η,V>0 | Positivité primitive ; q,M,w>0 sont ensuite prouvés |
| q est la marginale de p | q est défini par l'intégrale, pas choisi indépendamment |
| M=∫Vu et m=∫wfu, n=∫wLu | Définitions équivalentes prouvées dans `M_eq_conditional`, `m_eq_conditional`, `n_eq_conditional` |
| f et g sont les dérivées de log u | Définis par les dérivées partielles réelles de log(p/q) |
| ∂x log M=m+n | Démontré par dérivation sous l'intégrale et calcul du quotient |
| Intégration de Lebesgue sur une période | Mesures non normalisées sur le rectangle fondamental |
| Aucun calcul en temps | Aucun dérivé temporel ni indépendance temporelle de V n'est ajouté |

Le temps est fixé : la preuve ne demande pas une régularité temporelle aux
coefficients originaux du théorème d'existence. Elle ne remplace pas les
coefficients Borel de ce théorème par une hypothèse globale de lissité ;
elle formalise le calcul auxiliaire lisse auquel le livre recourt avant les
passages à la limite. Une densité seulement Sobolev n'est pas incluse dans
cet énoncé.

La masse totale un et la borne stricte de corrélation ne sont pas nécessaires
à **l'égalité** et sont omises. Cela rend ce résultat plus général, sans
restreindre le cadre du livre. Ces hypothèses retrouvent leur rôle pour les
lois de probabilité et la coercivité utilisée ensuite dans l'inégalité.
Aucune borne uniforme sur une famille de tores, aucun majorant de dérivée
supplémentaire et aucune hypothèse d'existence d'une solution ne sont ajoutés.

## Organisation des preuves

1. `TorusData.lean` : données primitives ; `smooth_marginal` prouve la
   régularité à tous les ordres des intégrales conditionnelles ; tous les
   coefficients et flux dérivés sont construits, positifs et réguliers où requis.
2. `TorusScores.lean` : calcul réel des scores, de log M, des premières
   dérivées des coefficients et identité intégrée non centrée depuis les
   mêmes données. Pas de formule intégrée fournie comme prémisse.
3. `ConditionalCentering.lean` : annulations des moyennes pondérées, avec
   moyennes définies par leurs vraies intégrales.
4. `CenteredIdentity.lean` : centrage du flux de prix, annulation périodique du
   flux mixte, flux de facteur, assemblage quadratique et identité finale.
5. `TorusEntropy.lean` : centrage quantitatif, positivité de K, coercivité,
   absorption des trois restes et inégalités finales avec α/8 et α/4.
6. `EntropyExamples.lean` : témoin de cohérence des hypothèses avec une densité
   couplée positive non constante et une variance dépendant réellement du prix.

Les fichiers des étapes précédentes restent utilisés :
`PeriodicCalculus`, `ConditionalDifferentiation`, `RectangleFlux`, `FactorFlux`,
`MixedFlux`, `PriceFlux`, `SmoothDivergence`, ainsi que les calculs algébriques
initiaux `Core`, `Centering`, `Entropy`. Certains anciens lemmes d'assemblage
restent formulés conditionnellement ; **le théorème final ne demande pas leurs
prémisses comme entrées externes**.

Attention : `regularized_calibration` dans `Core.lean` traite `(c+Qv)/(c+R)`.
Ce n'est pas le quotient régularisé au seul dénominateur ; ce lemme n'intervient
pas dans l'identité centrée finale.

## Contrôles

- Compilation du projet par `lake build`.
- `Verify.lean` imprime les axiomes de chaque théorème public.
- `Inspect.lean` affiche les champs des données primitives et le type final.
- Aucun `sorry`, `admit` ou axiome analytique ajouté.
- Le témoin `coupledExample` montre que les données sont réalisables, et
  `coupledExample_variance_depends_on_price` prouve que sa variance n'est pas
  indépendante du prix.
- `verification/` contient les sorties du compilateur, les empreintes des
  fichiers et le rapport courant. Les rapports des étapes antérieures sont
  conservés explicitement comme historiques.

Les avertissements restants concernent le style de tactiques ou des paramètres
auxiliaires inutilisés. Le livre et ses fichiers publics n'ont pas été modifiés.

## Reproduction

Lean est fixé à 4.34.0 par `lean-toolchain`. Le commit complet de Mathlib est
dans `MATHLIB_REV`, les autres dépendances dans `lake-manifest.json`.
Si la copie locale de Mathlib manque :

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib
git -C mathlib checkout --detach "$(cat MATHLIB_REV)"
```

Avec Lean/Lake disponibles, depuis le dossier du projet :

```sh
lake update
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean Inspect.lean
```

Le cache de Mathlib et les outils ne sont pas inclus dans l'archive légère.
La première installation peut nécessiter un accès réseau et de l'espace disque.

## Raccordement faible direct (26 octobre 2026)

Voir `WEAK_CONNECTION_STATUS.md` pour les identités maintenant dérivées et
la distinction indispensable entre estimations à approximation fixée et
budgets uniformes de la limite. Les nouvelles preuves sont dans
`ActualWeakClosure.lean` et `WeakRootWeightedProducts.lean`.
Le théorème complet sous les seules hypothèses du livre reste ouvert.

## Raccordement scalaire temporel

`ScalarTimeAveraging.lean` et `ScalarCurveGrid.lean` dérivent l'équation
marginale discrète et sa conservation de masse à partir de l'équation
scalaire lisse indépendante. `ScalarAveragedBounds.lean` dérive l'ellipticité
uniforme des coefficients moyennés, et `ScalarAveragingConsistency.lean`
prouve leur consistance uniforme sur le tore fixé. La grille complète est
alors construite par le théorème d'existence finie déjà vérifié. L'existence
de la solution scalaire fournie à cette étape reste à construire sous les
hypothèses originales ; aucun résultat d'existence faible global n'est annoncé.

## Énergie uniforme des grilles sur le tore fixé

Les dérivées spatiales des coefficients moyennés, les sources scalaires et
les enveloppes de facteurs lissés sont maintenant contrôlées uniformément
en grille. `FiniteGridUniformEnergy.lean` assemble ces estimations sur les
systèmes réellement construits : mêmes coefficients de Fourier, équations
finies, entropie, dissipation et pénalisation H4. Voir `GRID_ENERGY_STATUS.md`
pour la portée exacte et les étapes de compacité encore ouvertes.

## Contrôle spatial des trajectoires finies

`FiniteGridSpatialControl.lean` assemble les mêmes trajectoires, équations,
coefficients de Fourier, énergies, estimations de Fisher, gradients L1 et
translations spatiales uniformes. Les règles d'intégration et la translation
périodique sont prouvées. Voir `GRID_SPATIAL_STATUS.md` pour les énoncés et
les limites : les translations temporelles et la compacité complète restent
ouvertes, ainsi que les étapes extérieures du théorème original.

## Contrôle temporel des moments

`TrajectoryMomentInterpolant.lean` rassemble les mêmes trajectoires et tous
les contrôles précédents avec les translations temporelles L1 des moments
finis. Les incréments sont tirés des résidus effectivement nuls, le générateur
est contrôlé par calibration, et la pénalisation H4 est estimée avec ses
vrais produits de dérivées ; sa convergence vers zéro est également prouvée.
Voir `GRID_MOMENT_TIME_STATUS.md` pour la portée exacte : il reste à passer
des moments à la compacité forte des densités, puis au théorème complet.

## Densité des tests périodiques et temps faible (étape actuelle)

La densité uniforme de Fourier est maintenant raccordée aux véritables modes
du schéma et aux fonctions continues périodiques du rectangle. Le passage au
tore est construit par quotient; aucune densité de tests n'est postulée. Les
translations temporelles des moments sont contrôlées pour tous ces tests,
uniformément en N et kappa, et éventuellement en m. Ceci ne prouve pas encore
la compacité forte des densités. Voir `CONTINUOUS_TEST_TIME_STATUS.md`. Les
mentions antérieures d'exhaustion/densité restant ouvertes sont dépassées
pour cette étape auxiliaire lisse; les limites de PDE restent à prouver.

## Densité effective sur le cylindre (étape actuelle)

Les sommes discrètes sont maintenant les intégrales d'une même densité
constante par cellules et prolongée par zéro en temps. Sa mesurabilité, sa
masse L1=T, son contrôle spatial L1 et les erreurs temporelles aux deux bords
sont prouvés. Les moments contre tous les tests continus périodiques sont
contrôlés pour cette densité effective. La compacité forte reste ouverte.
Voir `ACTUAL_DENSITY_SPACE_TIME_STATUS.md`.

## Convolutions spatiales et contrôle temporel fort (étape actuelle)

Les moments effectifs donnent maintenant un contrôle des translations
temporelles dans la vraie norme L1 de l'espace-temps, après convolution par
tout noyau continu périodique fixé. L'approximation Fourier du noyau, son
erreur uniforme sur toute la famille et la représentation de rang fini sont
démontrées. Le retrait du lissage et la compacité forte restent ouverts.
Voir `SPATIAL_FILTER_COMPACTNESS_STATUS.md`.
