> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Construction stochastique scalaire — 4 novembre 2026

## État actuel — neuf étapes scalaires fermées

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

## Checkpoint précédent — Doob L2 et Gronwall quantitatif (4 novembre 2026)

`martingale_grid_square_maximal` démontre Doob L2 sur toute grille ordonnée.
La preuve teste la propriété de sous-martingale contre les accroissements
positifs du maximum courant ; l'intégrabilité des produits est déduite des
moments L2. `continuous_martingale_square_maximal` en déduit
E[‖X‖∞²] ≤ 4 E[X_T²] pour une martingale à trajectoires continues mesurables.
L'intégrabilité du supremum est démontrée par Fatou, sans être présupposée.

`bounded_le_of_integral_gronwall` démontre E(t) ≤ A exp(Ct) à partir de
E(t) ≤ A + C ∫₀ᵗ E(s) ds pour une erreur mesurable bornée non négative.
Il ne demande ni continuité de E, ni dérivation sous une espérance.

Ces trois modules (16 déclarations, 327 lignes) sont vérifiés par compilation
complète et contrôle des axiomes ; rapport `/tmp/lsv-doobl2-validation.json`.
**Le point 4 reste partiel** : l'application aux intégrales et différences
des solutions LSV scalaires n'est pas encore assemblée. Les outils généraux
ne sont pas comptés comme un théorème de stabilité déjà démontré.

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

## Sous-programme de fermeture des points 2 et 4 : neuf étapes

Ces numéros sont ceux du sous-programme scalaire ; les quinze points du
programme de référence dans `WHOLE_SPACE_COMPLETION_STATUS.md` sont inchangés.

| Étape | Objet | État vérifié et reste à faire |
| --- | --- | --- |
| 1 | Intégrale stochastique contre M | Fermée pour l'intégrale normalisante effective : convergence en énergie des intégrandes, convergence L2 des intégrales, adaptation, continuité presque sûre et départ en zéro. Ce n'est pas une théorie générale d'Itô. |
| 2 | Normalisation et Brownien | Fermée sur [0,T], depuis les données originales : identité caractéristique exacte, lois gaussiennes, indépendance du passé et indépendance jointe des accroissements. W est la même limite normalisée. |
| 3 | EDS scalaire originale | Fermée pour la même loi et le même Brownien : inversion à chaque temps, convergence L2 des intégrandes vers sqrt(a), intégrale par complétion L2 avec unicité des versions continues et isométrie sur [0,t], puis égalité de processus de l’EDS. |
| 4 | Existence forte, unicité trajectorielle, stabilité | Fermée sous H1 : existence forte et unicité trajectorielle sur le même espace, transport effectif de l'EDS et stabilité quantitative pour la norme uniforme des trajectoires. La solution et ses approximations sur la droite sont construites avec un même Brownien ; leur convergence L2 uniforme est démontrée sans moment de position initiale. |
| 5 | Densité et bornes gaussiennes | Fermée : la vraie série de paramétrix représente les lois, avec bornes gaussiennes bilatérales globales pour le noyau. Les lois initiales arbitraires ont les bornes mélangées correspondantes, sans moment initial. Preuve : `ScalarOriginalGaussianKernel` et `ScalarEulerPositiveGaussianDensity`. |
| 6 | Version borélienne et positivité stricte | Fermée : la même densité explicite, `scalarParametrixInitialMixture`, est borélienne et strictement positive à tout point de l’espace et à chaque temps de (0,T], et représente ces mêmes lois. Aucun changement de densité entre les conclusions. |
| 7 | Fokker–Planck et identification avec q | Fermée : l'équation réelle et la bonne loi initiale sont démontrées pour le même P et le même Brownien que l'EDS. L'unicité scalaire est établie après construction effective des densités L2 ; elle identifie ces marginales à la cible analytique q. |
| 8 | Convergence de tous les q_n vers cette cible | Fermée : toute la famille des lois scalaires périodiques recentrées converge vers les vraies marginales de cette même diffusion, uniformément en temps contre chaque test continu borné. |
| 9 | Assemblage et audit terminal | Fermée : `scalarEuler_exists_positive_gaussian_density` déduit les conclusions depuis les coefficients originaux et H1 ; existence forte/unicité/stabilité restent les théorèmes séparés de l’étape 4 sous ces mêmes hypothèses. Compilation complète, signatures et axiomes vérifiés ; relectures indépendantes des raccordements. Voir `SCALAR_NINE_STAGE_AUDIT.json`. |

## Checkpoint historique — inversion et étape alors suivante

1. `ElementaryIntegralContraction` démontre le contrôle L2 d'une transformée
   prévisible bornée d'une martingale, sans lui supposer de compensateur.
2. `ElementaryProcessComposition` étend l'inversion exacte aux temps situés
   à l'intérieur des cellules. `ScalarInverseIntegralLimit` l'applique à
   l'erreur W-I_n : l'erreur d'inversion est au plus a_max E[(W_t-I_n(t))²].
   Un passage à la limite suffit ; aucune permutation de deux limites.
3. `ScalarInverseIntegrand` démontre la convergence effective des coefficients
   réciproques vers sqrt(a) dans L2(dt dP).
4. `UniformGridItoIntegral` démontre l'unicité de la complétion pour toutes
   les suites bornées adaptées sur ces grilles, avec des bornes pouvant dépendre
   de n. Les versions continues coïncident hors d'un seul ensemble nul.
5. `UniformStepPrefixEnergy` puis `UniformGridItoIsometry` traitent la dernière
   cellule partielle et établissent l'isométrie sur chaque [0,t].
6. `ScalarWeakSDE` assemble le résultat depuis (H1), sans supposer P, W, une
   convergence d'intégrandes, une intégrale stochastique ou une solution d'EDS.

La prochaine étape scalaire est de terminer le point 4 par la stabilité
quantitative vis-à-vis de la donnée initiale et du coefficient local. Le
transport de l’EDS et de l’intégrale d’Itô est maintenant fermé par
`scalarSDE_exists_strong_solution`. La stabilité doit fournir les estimations
utiles au livre ; la convergence déjà prouvée du schéma d’Euler ne remplace
pas ce théorème général.

## Checkpoint historique — résultat et limite alors obtenus

Le théorème `scalarEuler_exists_martingale_quadratic_variation`, dans
`LSV/ScalarEulerQuadraticVariationLimit.lean`, part des valeurs originales
des coefficients, des deux dérivées faibles spatiales de a avec les bornes
de (H1), de T>0 et d'une probabilité initiale quelconque sur R. Il produit
une même loi P sur C([0,T], R) et une sous-suite des lois d'Euler effectives.
Il démontre leur convergence étroite, la loi initiale de P, ainsi que les
propriétés suivantes pour la filtration naturelle des coordonnées :

    A_t = intégrale de 0 à t de a(s,Z_s) ds,
    M_t = Z_t - Z_0 + A_t/2,
    M et M²-A sont des martingales.

La variation quadratique de M est identifiée par convergence en moyenne
quadratique des sommes de carrés sur toute famille de partitions
déterministes de maille tendant vers zéro. Les bornes concernent les
incréments ; aucun moment de Z_0 n'est requis. Le coefficient a reste
borélien en temps. Sa continuité spatiale presque partout en temps est
celle des représentants de (H1), non une nouvelle hypothèse.

**L’EDS scalaire est maintenant formalisée**, par le théorème
`scalarEuler_exists_weak_sde` décrit ci-dessus. Restent l’existence forte,
la stabilité générale, l’identification avec la courbe q construite analytiquement
et la positivité stricte de sa densité. Les
points 2 et 4 du programme restent partiels. Ce résultat scalaire ne ferme
pas la reconstruction stochastique du système LSV joint au point 14.

## Chaîne de preuve vérifiée

### Schéma effectif et martingales discrètes

Le coefficient a est prolongé par a_min hors de [0,T] et moyenné sur chaque
cellule temporelle. La transition partant de x est la gaussienne de moyenne
x-h*a_moy/2 et de variance h*a_moy. L'extension de la loi par Ionescu–Tulcea,
la loi conditionnelle de la coordonnée suivante et sa densité positive
étaient déjà construites. Aucun coefficient seulement borélien en temps
n'est échantillonné ponctuellement.

`ScalarEulerCompensated` et `ScalarEulerQuadraticCompensator` construisent
les innovations centrées, leur somme M_k et le compensateur A_k. Ils prouvent
les deux propriétés de martingale pour la filtration discrète effective.
Le calcul est fondé sur les deux premiers moments du noyau gaussien, et
l'intégrabilité des produits est démontrée. En particulier,

    E[M_k²] = E[A_k] <= k*h*a_max.

A_k est exactement la somme des intégrales du coefficient original gelé
en espace sur les cellules, pas une variance postulée.

### Loi limite sur les trajectoires continues

L'interpolation polygonale, les moments exponentiels pondérés et la borne

    E[|Z_t-Z_s|⁴] <= C_0 |t-s|²,
    C_0 = 48 exp((a_max/2)(1+sqrt(T))),

permettent de construire des compacts par Arzelà–Ascoli. La tension,
Prokhorov, la loi initiale et la conservation de cette borne à la limite
sont démontrés dans la chaîne `ScalarContinuousPathLimit`. La tension de
la position initiale utilise seulement que mu_0 est une probabilité.

La continuité en la trajectoire de l'intégrale du coefficient original
est déduite de la régularité spatiale de (H1). Il n'y a pas de passage
injustifié à la limite contre un coefficient discontinu en temps.

### Contrôle des erreurs et passage des espérances

`ScalarPolygonalCell`, `ScalarEulerBracketError` et
`ScalarOriginalBracketConsistency` comparent le compensateur discret à
l'intégrale du coefficient le long de la trajectoire interpolée. Ils
produisent une erreur de quatrième moment majorée par C*(n*h)^4*h².

`ScalarEulerGridTimes` utilise le point de grille suivant s. Ainsi un
test du passé de l'interpolation à s est mesurable avant le début de
l'incrément discret testé : aucune anticipation n'est cachée.
`ScalarEulerCompensatedConsistency` traite les erreurs hors grille et
fournit, pour les compensateurs et les martingales, une borne commune
C*(h²+h⁴), uniforme en la loi initiale.

`ContinuousLawMomentConvergence` déduit de la convergence étroite et des
moments uniformes la convergence des espérances d'observables continues
non bornées. Le moment et l'intégrabilité de la limite y sont établis
par Portmanteau. `ScalarMomentErrorBounds` et
`ScalarCompensatedObservationError` contrôlent les erreurs des carrés
par Cauchy–Schwarz ; aucun bornage de M_s n'est supposé.

`ScalarEulerLimitMartingaleTests` en déduit les deux identités contre tous
les tests continus bornés dépendant du passé, pour la même loi P.

### Filtration naturelle et variations quadratiques

`ScalarNaturalPathFiltration` identifie la filtration des coordonnées à
la tribu engendrée par la trajectoire arrêtée. L'égalité des intégrales
contre les tests continus bornés détermine les deux mesures positives
associées à un poids signé intégrable. `ContinuousPastMeasureSeparation`
passe ainsi à tous les événements mesurables du passé.
`ScalarContinuousPastMartingale` donne les véritables identités
conditionnelles, puis `ScalarEulerMartingaleLimit` les applique à P.

`ScalarPathBracketProperties` démontre que A est continu, croissant,
nul en zéro et dépend seulement du passé ; la mesurabilité adaptée en
découle. Il identifie également A à l'intégrale de a, sans le prolongement
temporel auxiliaire.

`MartingaleQuadraticIncrement` prouve

    E[(M_t-M_s)² - (A_t-A_s) | F_s] = 0.

Le produit M_s*(M_t-M_s) est traité en L2. Sur une partition ordonnée tau,
les résidus successifs sont orthogonaux dans L2. Leurs seconds moments
sont contrôlés dans `ScalarQuadraticResidualMoments`. Le théorème
`scalarPath_quadratic_partition_error` en déduit

    E[(somme (Delta M_k)² - (A_fin-A_debut))²]
      <= B * somme (Delta t_k)²
      <= B * T * maille,

avec B = 16*(C_0+(a_max/2)^4*T²)+2*a_max².
`ScalarQuadraticVariation` obtient alors la convergence en moyenne
quadratique pour toute famille de partitions déterministes de maille
positive ou nulle tendant vers zéro. Le théorème terminal déduit toutes
les propriétés utilisées des seules données originales de (H1).

Ce résultat historique de variation quadratique ne revendique ni une convergence
uniforme en probabilité sur l’ensemble des temps, ni une théorie générale
des intégrales d’Itô.
Il identifie déjà la variation quadratique de la partie martingale par
une convergence de sommes démontrée, et non par une simple appellation.

## Checkpoint historique — questions scalaires alors ouvertes

1. Prouver l’existence forte et la stabilité générale.
   L’EDS faible et l’unicité trajectorielle sont désormais démontrées. Il reste
   la construction mesurable depuis la donnée initiale et le Brownien ;
   l’implication classique de Yamada–Watanabe n’est pas importée comme axiome.
2. Identifier la loi marginale avec la courbe q déjà construite par la PDE.
   Les hypothèses du théorème d'unicité de cette courbe doivent être
   vérifiées pour les marginales du processus ; elles ne sont pas supposées.
3. Prouver la positivité stricte de la densité limite. La positivité des
   densités de chaque pas d'Euler ne suffit pas ; leur majoration par le
   dernier noyau est de l'ordre de 1/sqrt(h*a_min).

Aucune preuve externe de superposition, d'existence d'EDS, de minoration
d'Aronson ou de caractérisation brownienne n'est ajoutée comme axiome.
Les bibliothèques externes BrownianMotion et MathFin examinées auparavant
ne sont pas intégrées. Toutes les nouvelles preuves utilisent la version
locale de mathlib et les résultats déjà compilés du projet.

## Validation historique du bloc martingales

Compilation complète réussie : 4 656 tâches. Les 25 nouveaux modules
contiennent 118 déclarations publiques, soit 2 418 lignes de source.
Les 2 986 contrôles de signatures et les 3 330 contrôles d'axiomes
réussissent. Seuls `propext`, `Classical.choice` et `Quot.sound` apparaissent.
Le contrôle lexical de toutes les 728 sources locales, après retrait des
commentaires imbriqués et des chaînes, ne trouve aucun `sorry`, `admit`,
`axiom`, `unsafe` ou `native_decide`.

Journaux : `/tmp/lsv-martingale-full-build.log`,
`/tmp/lsv-martingale-signatures.log`, `/tmp/lsv-martingale-axioms.log`.
Bilan : `/tmp/lsv-martingale-validation.json`.
