# Catalogue des résultats formalisés au-delà du théorème LSV

État vérifié le 28 novembre 2026.

Ce catalogue sélectionne les résultats mathématiques significatifs du dépôt,
regroupés par familles. Il exclut le terminal principal d'existence faible LSV.
Un même groupe rassemble parfois plusieurs formulations ou applications.
Une implication avec des hypothèses explicites est un théorème démontré ;
elle n'affirme pas que ses données d'entrée existent dans tous les modèles.

## Portée et méthode

- L'index textuel complet contient **6098** déclarations `theorem` ou `lemma`,
  réparties dans **1619** modules du relevé, pour **159923** lignes de sources.
  Ce nombre inclut les étapes techniques et les théorèmes privés ; il ne compte
  pas des résultats de recherche indépendants.
- La sélection ci-dessous comporte **55** familles et **71** énoncés représentatifs.
  Les fichiers, numéros de ligne et signatures ont été relevés dans les sources.
- `FormalizedResultsInventoryAudit.lean` importe le projet et contrôle les
  dépendances de chaque représentant par `#print axioms`. Le résultat exécuté est
  consigné dans la section Validation.
- L'[index CSV complet](FORMALIZED_DECLARATIONS.csv) contient les noms qualifiés,
  modules, lignes et extraits des énoncés. Les noms privés sont indicatifs ;
  les noms de la sélection sont contrôlés par Lean. C'est un index de navigation,
  pas une preuve que chacun des 6 000 énoncés est utile ou nouveau.
- La nouveauté d'une formalisation et la nouveauté mathématique sont deux
  questions différentes. Ni l'absence d'un doublon dans Mathlib, ni une
  priorité scientifique ne sont établies par cet inventaire.
- Certaines preuves mathématiquement générales sont encore indexées par
  `OriginalLSVCoefficientValues`, essentiellement pour accéder à l'horizon T.
  Leur réutilisation directe hors du dépôt demanderait une extraction de ces
  interfaces ; elles ne sont pas toutes prêtes à être soumises à Mathlib.

## Les ensembles les plus substantiels

Pour une présentation indépendante du modèle LSV, les ensembles les plus
consistants sont : (i) calcul stochastique et caractérisation brownienne,
(ii) unicité/scalarisation de Fokker–Planck et construction de la diffusion
cible, (iii) règles de chaîne faibles et dissipation pondérée,
(iv) représentants BV et entrée en entropie, (v) critères de tension et
convergence forte des produits/flux. Leur intérêt est leur preuve vérifiée
et leur réutilisabilité, sans revendiquer de nouveaux théorèmes classiques.



## Analyse et calcul faible

### 1. Produits pondérés non bornés

Si p_n converge fortement dans L1 et presque partout, h_n converge presque partout et un moment d'ordre s>1 de h_n sous p_n est uniformément borné, alors h_n p_n converge dans L1 vers h p.

**Portée :** général.

**Hypothèses et limites :** Le moment pondéré s>1 est une hypothèse réelle ; la convergence L1 de p_n seule ne suffit pas.

**Énoncés vérifiés :**

- `LSV.weighted_products_L1` — [LSV/WeightedProducts.lean:126](LSV/WeightedProducts.lean#L126).

### 2. Convergence des entropies par Vitali

Sur une mesure finie, une borne L^m uniforme, m>1, et la convergence presque partout donnent la convergence L1 de p_n log p_n. Un critère de croissance sous-linéaire par rapport à une fonction W fournit l'intégrabilité uniforme.

**Portée :** général.

**Hypothèses et limites :** Le résultat est une spécialisation démontrée de mécanismes classiques de Vitali ; ce n'est pas une nouvelle version universelle de Vitali.

**Énoncés vérifiés :**

- `LSV.entropy_vitali_Lp` — [LSV/EntropyVitali.lean:182](LSV/EntropyVitali.lean#L182).

- `LSV.growth_uniformIntegrable` — [LSV/EntropyVitali.lean:62](LSV/EntropyVitali.lean#L62).

### 3. Entropies sur un espace de mesure infinie

Une fonction de confinement W, l'intégrabilité de exp(-W-1), une borne L^m et un moment uniforme de W^2 sous p_n contrôlent les queues des entropies et donnent leur convergence globale L1.

**Portée :** général.

**Hypothèses et limites :** Les moments de confinement affichés sont indispensables à cet énoncé ; la seule tension ne prouve pas la convergence de l'entropie.

**Énoncés vérifiés :**

- `LSV.global_entropy_L1` — [LSV/GlobalEntropyConvergence.lean:15](LSV/GlobalEntropyConvergence.lean#L15).

### 4. Convergence forte de toutes les racines

Pour des densités non négatives, p_n vers p dans L1 entraîne p_n^(1/r) vers p^(1/r) dans L^r pour tout r>=1. La même limite et la même suite servent pour tous les exposants.

**Portée :** général.

**Hypothèses et limites :** Ne donne aucune convergence de gradients sans budget supplémentaire.

**Énoncés vérifiés :**

- `LSV.density_root_strong_convergence` — [LSV/DensityRootStrongConvergence.lean:48](LSV/DensityRootStrongConvergence.lean#L48).

- `LSV.same_density_all_root_limits` — [LSV/DensityRootStrongConvergence.lean:75](LSV/DensityRootStrongConvergence.lean#L75).

### 5. Règle de chaîne faible pour les racines

La dérivée faible de p^(1/r) est identifiée à r^(-1)p^(1/r-1) Dp, avec traitement du zéro. Une dissipation pondérée et un moment inverse donnent son intégrabilité L^r.

**Portée :** général en dimension deux.

**Hypothèses et limites :** Version codée sur R², dans une direction fixée, pour 1<r<2 et avec les intégrabilités explicites du théorème.

**Énoncés vérifiés :**

- `LSV.weak_density_root_chain_closed` — [LSV/ClosedWeakRootChain.lean:37](LSV/ClosedWeakRootChain.lean#L37).

- `LSV.weighted_dissipation_root_chain` — [LSV/ClosedWeakRootChain.lean:65](LSV/ClosedWeakRootChain.lean#L65).

### 6. Annulation du gradient sur le zéro d'une densité

La dérivée faible Dp d'une fonction non négative s'annule presque partout sur {p=0}. Cette propriété est déduite, et non supposée dans la règle de chaîne finale.

**Portée :** général en dimension deux.

**Hypothèses et limites :** Énoncé directionnel sur R², pour p et Dp intégrables.

**Énoncés vérifiés :**

- `LSV.weak_nonnegative_derivative_zero_set` — [LSV/WeakDensityZeroSet.lean:52](LSV/WeakDensityZeroSet.lean#L52).

### 7. Produit et quotient en dérivées faibles

La dérivée faible de ub est U b + u B lorsque les fonctions, dérivées et produits croisés nécessaires sont intégrables.

**Portée :** général en dimension deux.

**Hypothèses et limites :** La règle n'est pas affirmée pour des produits arbitraires de fonctions W^{1,1}. Le quotient positif est traité séparément dans WeakInverseQuotient.lean.

**Énoncés vérifiés :**

- `LSV.weak_product_integrable` — [LSV/WeakProductRule.lean:86](LSV/WeakProductRule.lean#L86).

### 8. Inverse régularisé et quotient faible

Règle de chaîne pour un inverse régularisé, puis dérivée faible de u/(p+c) pour c>0, avec les vrais termes U/(p+c)-u Dp/(p+c)^2.

**Portée :** général en dimension deux.

**Hypothèses et limites :** Le passage à un dénominateur seulement localement positif utilise les modules de localisation ; ce théorème garde c>0.

**Énoncés vérifiés :**

- `LSV.weak_shifted_inverse` — [LSV/WeakInverseQuotient.lean:59](LSV/WeakInverseQuotient.lean#L59).

- `LSV.weak_quotient_positive_background` — [LSV/WeakInverseQuotient.lean:140](LSV/WeakInverseQuotient.lean#L140).

### 9. Différentiation faible d'une marginale

La dérivée en x de l'intégrale en y est l'intégrale en y de la dérivée faible, sous les budgets L1 requis.

**Portée :** général en dimension deux.

**Hypothèses et limites :** Version à deux coordonnées ; ne suppose pas une différentiation classique point par point.

**Énoncés vérifiés :**

- `LSV.weak_marginal_derivative` — [LSV/WeakMarginalDerivative.lean:56](LSV/WeakMarginalDerivative.lean#L56).

### 10. Convolution et dérivée faible

Le lissage d'une fonction à dérivée faible possède la dérivée classique attendue, égale au lissage de cette dérivée.

**Portée :** général en dimension deux.

**Hypothèses et limites :** Mollificateur concret et espace R² ; une présentation abstraite pour Mathlib demanderait d'extraire cette infrastructure.

**Énoncés vérifiés :**

- `LSV.weak_derivative_mollify` — [LSV/WeakMollification.lean:56](LSV/WeakMollification.lean#L56).

### 11. Identification variationnelle d'une dissipation

Dans un Hilbert réel, une forme linéaire dont le supremum quadratique 2l(u)-||u||² est fini admet un représentant de norme minimale ; sa norme au carré est exactement ce supremum.

**Portée :** général.

**Hypothèses et limites :** Il s'agit d'une conséquence formalisée de représentation hilbertienne, utile à la semi-continuité et à l'identification des gradients.

**Énoncés vérifiés :**

- `LSV.weak_dissipation_identification` — [LSV/WeakDissipation.lean:68](LSV/WeakDissipation.lean#L68).

- `LSV.quadratic_bound_representation` — [LSV/WeakDissipation.lean:41](LSV/WeakDissipation.lean#L41).

### 12. Représentation de formes linéaires sur Lp

Sur un espace muni d'une exhaustion croissante de mesure finie, une forme linéaire continue sur L^s est représentée par une densité dans L^r, pour r et s conjugués, avec la borne de norme attendue.

**Portée :** général.

**Hypothèses et limites :** L'égalité de représentation codée est formulée pour les tests mesurables bornés supportés dans un membre de l'exhaustion. Il ne faut pas la présenter comme un isomorphisme de dualité abstrait déjà empaqueté pour tous les espaces Lp.

**Énoncés vérifiés :**

- `LSV.lpFunctional_exists_power_density_on_cover` — [LSV/LpFunctionalGlobalRepresentation.lean:17](LSV/LpFunctionalGlobalRepresentation.lean#L17).

### 13. Reste de Taylor fort en norme L1

Le reste après translation et développement spatial à l'ordre deux est intégrable et sa norme L1 est majorée par ||v||³/2 fois la norme L1 de la troisième dérivée de Fréchet.

**Portée :** général en dimension deux.

**Hypothèses et limites :** Fonction C3 sur R² avec troisième dérivée intégrable ; la constante codée est non optimale. L'application aux profils gaussiens utilise des majorants supplémentaires.

**Énoncés vérifiés :**

- `LSV.planarTaylorTranslationRemainder_L1` — [LSV/PlanarAdjointTaylorL1.lean:33](LSV/PlanarAdjointTaylorL1.lean#L33).

## Temps, BV et compacité

### 14. Représentant BV d'une inégalité distributionnelle

À partir de E'<=D au sens distributionnel et des intégrabilités locales, construction d'un représentant localement BV, continu à droite, avec H(t)-H(s)<=integrale_s^t D pour tous s<=t intérieurs.

**Portée :** général.

**Hypothèses et limites :** Le représentant est localement BV sur l'intervalle ouvert ; aucune variation totale finie jusqu'à un bord singulier n'est affirmée.

**Énoncés vérifiés :**

- `LSV.distribution_entropy_global_BV` — [LSV/GlobalDistributionBV.lean:38](LSV/GlobalDistributionBV.lean#L38).

### 15. Entrée en entropie pour les fonctions BV

Une inégalité intégrée H(t)-H(s)+c integrale A<=integrale f et une coercivité exp(2H)<=QA donnent une borne logarithmique à temps positif, indépendante de l'entropie initiale.

**Portée :** général.

**Hypothèses et limites :** Les sauts descendants et la partie singulière admissible sont traités ; la coercivité et le budget de forçage restent des hypothèses.

**Énoncés vérifiés :**

- `LSV.entropy_entry_from_energy_BV` — [LSV/BVEntropyEnergyEntry.lean:12](LSV/BVEntropyEnergyEntry.lean#L12).

### 16. Traces BV aux extrémités

Construction de traces pour les entropies corrigées par leur primitive de forçage, et identification d'une trace terminale finie sous les bornes affichées.

**Portée :** général.

**Hypothèses et limites :** Une trace initiale infinie n'est pas exclue artificiellement. Ce n'est pas un théorème global BV sans budget au bord.

**Énoncés vérifiés :**

- `LSV.entropy_terminal_finite_trace` — [LSV/BVEntropyEndpointTraces.lean:12](LSV/BVEntropyEndpointTraces.lean#L12).

- `LSV.corrected_entropy_extended_traces` — [LSV/BVEntropyEndpointTraces.lean:60](LSV/BVEntropyEndpointTraces.lean#L60).

### 17. Compacité forte des approximations de Fourier

Construction d'une sous-suite convergente en L1 à partir du contrôle spatial, des moments de Fourier en temps et des approximations de rang fini.

**Portée :** spécifique à la construction périodique.

**Hypothèses et limites :** Résultat concret pour la famille périodique construite ; ce n'est pas l'énoncé complet du théorème abstrait de Simon.

**Énoncés vérifiés :**

- `LSV.SelectedFiniteDensitySequence.density_strong_subsequence` — [LSV/ActualDensityStrongCompactness.lean:52](LSV/ActualDensityStrongCompactness.lean#L52).

- `LSV.SmoothPeriodicScalarCurve.exists_actual_density_strong_subsequence` — [LSV/ActualDensityStrongCompactness.lean:81](LSV/ActualDensityStrongCompactness.lean#L81).

### 18. Courbe de probabilités à partir des moments

Représentation des fonctionnelles positives de moments par des probabilités sur le tore et continuité étroite de la courbe obtenue.

**Portée :** réutilisable après extraction des interfaces.

**Hypothèses et limites :** Les propriétés des moments sont déduites pour la construction choisie ; l'outil utilise Riesz et les objets de tore existants.

**Énoncés vérifiés :**

- `LSV.SelectedFiniteDensitySequence.torusMoment_riesz_probability` — [LSV/ConstructedTorusProbabilityCurve.lean:11](LSV/ConstructedTorusProbabilityCurve.lean#L11).

- `LSV.SelectedFiniteDensitySequence.torusLaw_continuous` — [LSV/ConstructedTorusProbabilityCurve.lean:36](LSV/ConstructedTorusProbabilityCurve.lean#L36).

### 19. Entrée uniforme pour une inégalité de Riccati

Une sous-solution non négative de I'<=-c I²+C(1+I) satisfait une borne de type C'(1+1/t), indépendante de sa valeur initiale. Le résultat sert aux moments du score.

**Portée :** général.

**Hypothèses et limites :** Énoncé différentiable à l'intérieur de l'intervalle ; la version BV pour l'entropie constitue une autre famille du catalogue.

**Énoncés vérifiés :**

- `LSV.riccati_uniform_entry` — [LSV/RiccatiUniformEntry.lean:68](LSV/RiccatiUniformEntry.lean#L68).

## Conditionnement et flux

### 20. Transport de l'espérance conditionnelle par la loi

Une formule de conditionnement établie sous une loi jointe se transporte à toute paire aléatoire ayant exactement cette loi.

**Portée :** général.

**Hypothèses et limites :** Égalité des lois, mesurabilité et intégrabilité sont requises ; aucune densité du nouvel espace probabilisé n'est nécessaire.

**Énoncés vérifiés :**

- `LSV.conditionalExpectation_of_pair_law` — [LSV/ConditionalExpectationLawTransport.lean:11](LSV/ConditionalExpectationLawTransport.lean#L11).

### 21. Moments positifs et inverses d'un rapport normalisé

Les moments de v/E[v] et de son inverse sont bornés par le produit des moments positifs et inverses de v. Les versions conditionnelles intègrent ensuite ces estimations fibre par fibre.

**Portée :** général.

**Hypothèses et limites :** Les moments des poids sont supposés à l'ordre indiqué ; le résultat ne fournit pas leur existence sans budget.

**Énoncés vérifiés :**

- `LSV.probability_calibrated_ratio_moments` — [LSV/ProbabilityCalibratedRatioMoments.lean:13](LSV/ProbabilityCalibratedRatioMoments.lean#L13).

### 22. Invariance par multiplicateur de la variable conditionnante

Pour h positif, borné et mesurable en X, E[h(X)V|X]=h(X)E[V|X], et le rapport calibré est inchangé.

**Portée :** général.

**Hypothèses et limites :** Aucune dérivée ni borne inférieure uniforme de h ; le théorème codé utilise son bornage supérieur pour l'intégrabilité.

**Énoncés vérifiés :**

- `LSV.conditional_variance_bounded_price_multiplier` — [LSV/ConditionalVarianceMultiplier.lean:38](LSV/ConditionalVarianceMultiplier.lean#L38).

### 23. Convergence forte du flux calibré

La convergence L1 des densités et des densités pondérées, avec les bonnes marginales et leur positivité, donne la convergence L1 du quotient calibré. La masse du flux ferme le passage de type Scheffé.

**Portée :** général sur un produit d'espaces mesurés.

**Hypothèses et limites :** Ni borne inférieure uniforme des dénominateurs ni convergence uniforme des rapports ne sont requises. La positivité de la marginale limite est une hypothèse explicite.

**Énoncés vérifiés :**

- `LSV.Calibration.flux_L1_tendsto` — [LSV/CalibratedFluxConvergence.lean:121](LSV/CalibratedFluxConvergence.lean#L121).

### 24. Convergence du flux mixte avec coefficient non borné

Convergence L1 des produits de racines utilisés dans les covariances mixtes, y compris avec multiplicateur non borné contrôlé par des moments.

**Portée :** général.

**Hypothèses et limites :** Les hypothèses d'intégrabilité uniforme et de convergence affichées restent nécessaires ; ce n'est pas une convergence pour toute suite de coefficients.

**Énoncés vérifiés :**

- `LSV.unbounded_mixed_flux_L1_tendsto` — [LSV/UnboundedMixedFluxConvergence.lean:63](LSV/UnboundedMixedFluxConvergence.lean#L63).

### 25. Complétion borélienne du moment conditionnel

Le quotient des moments fibre par fibre est complété par une valeur positive sur les fibres exceptionnelles ; il est mesurable et conserve l'identité de calibration presque partout.

**Portée :** général sur un produit d'espaces mesurés.

**Hypothèses et limites :** Mesurabilité, positivité et intégrabilité des densités et poids apparaissent explicitement. Cette complétion ne fournit pas une borne uniforme du dénominateur.

**Énoncés vérifiés :**

- `LSV.Calibration.completedConditionalMoment_measurable` — [LSV/BorelCompletedCalibration.lean:23](LSV/BorelCompletedCalibration.lean#L23).

- `LSV.Calibration.completedConditionalMoment_calibration` — [LSV/BorelCompletedCalibration.lean:80](LSV/BorelCompletedCalibration.lean#L80).

## Diffusions scalaires et EDP

### 26. Existence forte de la diffusion scalaire cible

Construction d'une application mesurable de la donnée initiale et d'un Brownien donnant la solution de dZ=-a(t,Z)dt/2+sqrt(a(t,Z))dW sur une base probabilisée donnée.

**Portée :** scalaire, avec a borné et uniformément positif.

**Hypothèses et limites :** Concerne la diffusion scalaire sous les hypothèses spatiales sur a ; ne prouve pas l'existence forte du système LSV couplé. La filtration est relativement complétée.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.scalarSDE_exists_strong_solution` — [LSV/ScalarStrongExistence.lean:51](LSV/ScalarStrongExistence.lean#L51).

### 27. Unicité trajectorielle de la diffusion scalaire

Deux solutions scalaires construites avec le même Brownien et la même valeur initiale sont indistinguables, sous les hypothèses de régularité du coefficient.

**Portée :** scalaire.

**Hypothèses et limites :** Aucune conclusion d'unicité du quotient conditionnel du modèle non linéaire.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.scalarSDE_pathwise_unique_of_brownian` — [LSV/ScalarWeakExistenceUniqueness.lean:15](LSV/ScalarWeakExistenceUniqueness.lean#L15).

### 28. Stabilité et convergence forte des approximations scalaires

Convergence dans L² de la norme uniforme des différences de solutions lorsque l'erreur initiale et l'erreur des coefficients le long de la solution cible tendent vers zéro.

**Portée :** scalaire.

**Hypothèses et limites :** Les moments demandés portent sur la différence initiale ; ce n'est pas un théorème d'erreur pour un algorithme de calibration LSV.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.scalarApproximation_strong_L2_convergence` — [LSV/ScalarApproximationStability.lean:24](LSV/ScalarApproximationStability.lean#L24).

### 29. Unicité de Fokker–Planck pour des probabilités

Deux courbes continues de probabilités satisfaisant la même équation scalaire de variance a et la même donnée initiale coïncident. Les densités et identités d'énergie nécessaires sont obtenues dans la preuve.

**Portée :** scalaire.

**Hypothèses et limites :** Coefficient a borélien, borné et uniformément positif ; opérateur précisément a(f''-f')/2. Ce n'est pas une unicité générale pour toute EDP non linéaire.

**Énoncés vérifiés :**

- `LSV.scalar_fokkerPlanck_probability_curve_unique` — [LSV/ScalarFokkerPlanckUniqueness.lean:16](LSV/ScalarFokkerPlanckUniqueness.lean#L16).

### 30. Moments uniformes du score scalaire

Pour tout p>0, integrale q |d_x log q|^p <= C_p(1+t^(-p/2)), avec constante indépendante de la période et de la densité initiale.

**Portée :** scalaire périodique.

**Hypothèses et limites :** Courbe scalaire périodique lisse et positive, a minoré et dérivées a_x,a_xx bornées ; l'énoncé fournit les paramètres explicites de l'interpolation.

**Énoncés vérifiés :**

- `LSV.SmoothPeriodicScalarCurve.score_all_moments_uniform` — [LSV/ScalarScoreAllMoments.lean:66](LSV/ScalarScoreAllMoments.lean#L66).

### 31. Densité scalaire positive et représentation gaussienne

La limite scalaire d'Euler est reliée à une densité positive, une représentation par paramétrix et des noyaux gaussiens positifs, avec une véritable solution d'Itô.

**Portée :** scalaire.

**Hypothèses et limites :** Les hypothèses de régularité spatiale et d'ellipticité sont celles de l'entrée ; ce n'est pas l'intégralité du théorème d'Aronson pour des matrices mesurables en dimension quelconque.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.scalarEuler_exists_positive_gaussian_density` — [LSV/ScalarEulerPositiveGaussianDensity.lean:57](LSV/ScalarEulerPositiveGaussianDensity.lean#L57).

### 32. Moments gaussiens uniformes du facteur approché

Budget exponentiel quadratique uniforme pour les lois effectivement construites, issu de la dérive unilatérale, de la diffusion bornée et du moment gaussien initial du facteur.

**Portée :** spécifique à la branche G0.

**Hypothèses et limites :** Aucune dérivée de b ni moment initial du prix ; la classe de coefficients et l'approximation sont concrètes.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.classical_actual_uniform_gaussian` — [LSV/Classical/OriginalUniformGaussian.lean:58](LSV/Classical/OriginalUniformGaussian.lean#L58).

### 33. Moyennes temporelles et enveloppes gaussiennes C3

Les dérivées spatiales d'ordre <=3 du véritable profil d'Euler normalisé ont un majorant polynomial-gaussien intégrable uniforme en temps et longueur de cellule.

**Portée :** outillage analytique d'approximation.

**Hypothèses et limites :** Constantes dépendant de la régularisation et de la localisation fixées ; aucune régularité temporelle supplémentaire des coefficients originaux.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve.normalizedEulerGaussianSource_uniform_derivative_envelope` — [LSV/Classical/WholeSpaceGaussianEulerProfileEnvelope.lean:20](LSV/Classical/WholeSpaceGaussianEulerProfileEnvelope.lean#L20).

### 34. Unicité pour des inégalités de Volterra singulières

Une fonction non négative bornée satisfaisant une inégalité de Volterra homogène s'annule si le noyau a une masse uniformément petite sur les courts intervalles terminaux. Le noyau en (t-s)^(-1/2) est traité explicitement.

**Portée :** général.

**Hypothèses et limites :** Les intégrabilités du noyau et de son produit avec la fonction sont des hypothèses ; aucune formule de Duhamel n'est fournie par cette implication.

**Énoncés vérifiés :**

- `LSV.volterra_zero_of_short_interval_mass` — [LSV/ScalarVolterraUniqueness.lean:45](LSV/ScalarVolterraUniqueness.lean#L45).

- `LSV.volterra_half_power_zero` — [LSV/ScalarVolterraUniqueness.lean:123](LSV/ScalarVolterraUniqueness.lean#L123).

## Constructions et entropie LSV

### 35. Lissage préservant une dérive unilatérale

Construction de dérives lissées avec croissance et majoration unilatérale communes, et convergence presque partout.

**Portée :** réutilisable pour des approximations de diffusions.

**Hypothèses et limites :** La branche ne demande pas de dérivée de la dérive originale ; les hypothèses de croissance G0 restent présentes.

**Énoncés vérifiés :**

- `LSV.smoothedFactorDrift_uniform_one_sided` — [LSV/ConcreteDriftApproximation.lean:128](LSV/ConcreteDriftApproximation.lean#L128).

- `LSV.smoothedFactorDrift_ae_tendsto` — [LSV/ConcreteDriftApproximation.lean:157](LSV/ConcreteDriftApproximation.lean#L157).

### 36. Identité et inégalité d'entropie centrée sur le tore

Contrôle de la dissipation centrée et des sources, avec le terme supplémentaire lié à la dépendance de la variance en prix ; simplification quand cette dépendance disparaît.

**Portée :** spécifique à la structure conditionnelle.

**Hypothèses et limites :** Cadre périodique lisse positif pour ces énoncés ; le passage faible utilise les modules de convergence dédiés.

**Énoncés vérifiés :**

- `LSV.TorusLSVData.centered_entropy_inequality` — [LSV/TorusEntropy.lean:236](LSV/TorusEntropy.lean#L236).

- `LSV.TorusLSVData.centered_entropy_inequality_price_independent` — [LSV/TorusEntropy.lean:402](LSV/TorusEntropy.lean#L402).

### 37. Dérivation temporelle de l'entropie conditionnelle

Calcul de la dérivée de l'entropie conditionnelle et raccordement au générateur, avec les annulations dues à la marginale.

**Portée :** spécifique à la structure conditionnelle.

**Hypothèses et limites :** Hypothèses de courbe lisse du module ; ne justifie pas à elle seule la règle de chaîne en temps pour toute solution faible.

**Énoncés vérifiés :**

- `LSV.SmoothEntropyCurve.entropy_derivative` — [LSV/TimeEntropy.lean:127](LSV/TimeEntropy.lean#L127).

- `LSV.SmoothEntropyCurve.classical_entropy_inequality` — [LSV/TimeEntropy.lean:166](LSV/TimeEntropy.lean#L166).

### 38. Existence d'un pas non linéaire positif à marginale prescrite

Existence d'un zéro du système fini pénalisé et d'une densité exponentielle positive de masse un, portant la marginale prescrite.

**Portée :** construction de Galerkin.

**Hypothèses et limites :** Entrée scalaire lisse positive satisfaisant son pas scalaire et base finie indépendante ; existence par argument de dimension finie, sans convergence de Newton.

**Énoncés vérifiés :**

- `LSV.PeriodicLSVCoefficients.finite_periodic_probability_step` — [LSV/FinitePeriodicStep.lean:88](LSV/FinitePeriodicStep.lean#L88).

### 39. Existence périodique et courbe de lois

La limite des systèmes finis donne une densité d'occupation, une courbe continue de probabilités sur le tore, la bonne trace initiale et la marginale scalaire.

**Portée :** construction LSV périodique.

**Hypothèses et limites :** Coefficients périodiques admissibles du profil ; résultat substantiel intermédiaire, distinct du théorème sur l'espace entier.

**Énoncés vérifiés :**

- `LSV.SmoothPeriodicScalarCurve.exists_periodic_probability_curve` — [LSV/PeriodicProbabilityCurveExistence.lean:15](LSV/PeriodicProbabilityCurveExistence.lean#L15).

## Probabilités et calcul stochastique

### 40. Inégalité maximale L2 de Doob en temps continu

Construction du budget E[sup |M|²] <= 4 E[|M_T|²] et du contrôle en probabilité correspondant, depuis des grilles denses.

**Portée :** général.

**Hypothèses et limites :** Le théorème abstrait reçoit explicitement les grilles et leurs propriétés ; sur un horizon compact elles sont instanciées dans les applications.

**Énoncés vérifiés :**

- `LSV.continuous_martingale_square_maximal` — [LSV/DoobL2Continuous.lean:65](LSV/DoobL2Continuous.lean#L65).

- `LSV.continuous_martingale_maximal_probability` — [LSV/DoobL2Continuous.lean:101](LSV/DoobL2Continuous.lean#L101).

### 41. Quatrième moment à partir d'un crochet à vitesse bornée

Si M²-A est une martingale et A(t)-A(s)<=L²(t-s), le quatrième moment des incréments est <=8 L^4(t-s)².

**Portée :** général, interface actuellement indexée par d.T.

**Hypothèses et limites :** Version réelle sur horizon fini, avec continuité et départ nul presque sûr. La constante n'est pas annoncée optimale.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.continuous_bounded_speed_clock_fourth_bound` — [LSV/ContinuousMartingaleLipschitzClockFourth.lean:111](LSV/ContinuousMartingaleLipschitzClockFourth.lean#L111).

### 42. Caractérisation brownienne de Lévy

Une martingale continue issue de zéro dont M²-t est une martingale est un Brownien : lois gaussiennes et indépendance par rapport à tout le passé sont démontrées.

**Portée :** général, interface actuellement indexée par d.T.

**Hypothèses et limites :** Version sur [0,T] ; les hypothèses portent ici sur de vraies martingales. La reconstruction localisée fournit les applications aux conducteurs locaux.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.finiteHorizonBrownian_of_continuous_unit_clock` — [LSV/LocalizedLevyCharacterization.lean:76](LSV/LocalizedLevyCharacterization.lean#L76).

### 43. Indépendance gaussienne par fonctions caractéristiques testées

Une identité de fonctions caractéristiques testée contre toute variable passée bornée implique la loi gaussienne et l'indépendance de la sigma-algèbre passée.

**Portée :** général.

**Hypothèses et limites :** Le facteur gaussien de la fonction caractéristique est une prémisse ; la caractérisation de Lévy le démontre dans son application.

**Énoncés vérifiés :**

- `LSV.gaussian_independent_of_tested_characteristic` — [LSV/GaussianCharacteristicIndependence.lean:66](LSV/GaussianCharacteristicIndependence.lean#L66).

### 44. Isométrie et unicité de l'intégrale d'Itô construite

L'intégrale obtenue par complétion des sommes élémentaires satisfait l'isométrie L². Les modules UniformGridItoIntegral et LocalizedUnitClockIntegralUniqueness établissent aussi son unicité.

**Portée :** réutilisable après extraction des interfaces.

**Hypothèses et limites :** Ce sont des intégrales construites dans les interfaces du projet, pas une nouvelle preuve générique pour tout semimartingale.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.IsUniformGridItoIntegral.isometry` — [LSV/UniformGridItoIsometry.lean:67](LSV/UniformGridItoIsometry.lean#L67).

### 45. Reconstruction de deux Browniens et intégrales inverses

Deux martingales locales à densités de crochet strictement positives sont normalisées en deux Browniens corrélés ; leurs intégrales inverses retrouvent les conducteurs originaux à tous les temps presque sûrement.

**Portée :** général, interface actuellement indexée par d.T.

**Hypothèses et limites :** Les conducteurs et leurs crochets sont les entrées de ce théorème général. Pas de borne inférieure uniforme ni moment inverse ajouté. L'existence des conducteurs LSV est fournie ailleurs.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.local_drivers_exists_global_brownian_reconstruction` — [LSV/LocalizedGlobalBrownianReconstruction.lean:18](LSV/LocalizedGlobalBrownianReconstruction.lean#L18).

### 46. Versions continues et complétion relative de la filtration

Construction d'une version adaptée, partout continue et initialement nulle, indistinguable d'une martingale locale presque sûrement continue.

**Portée :** général, interface actuellement indexée par d.T.

**Hypothèses et limites :** Version de départ nul sur horizon fini ; la filtration relativement complétée est construite, et non supposée complète.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.local_martingale_exists_regular_continuous_version` — [LSV/LocalMartingaleContinuousVersion.lean:16](LSV/LocalMartingaleContinuousVersion.lean#L16).

### 47. Arrêt optionnel continu avec convergence L1

Identité d'espérance conditionnelle après arrêt d'une martingale continue, obtenue par approximation des arrêts et convergence L1.

**Portée :** général, interface actuellement indexée par d.T.

**Hypothèses et limites :** Cadre exact du module : horizon compact et hypothèses de continuité/intégrabilité indiquées. Ce n'est pas un arrêt optionnel sans conditions.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.continuous_martingale_stopped_condExp` — [LSV/LocalizedOptionalSamplingL1.lean:62](LSV/LocalizedOptionalSamplingL1.lean#L62).

### 48. Localisateurs communs de deux martingales locales

Construction d'une même suite d'arrêts épuisants rendant deux martingales locales continues bornées et vraies martingales.

**Portée :** général, interface actuellement indexée par d.T.

**Hypothèses et limites :** Part du prédicat de martingale locale ; ne suppose pas leurs compensateurs quadratiques pour construire les arrêts.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.continuous_local_martingale_pair_common_bounded_stops` — [LSV/ContinuousMartingalePairBoundedStops.lean:63](LSV/ContinuousMartingalePairBoundedStops.lean#L63).

### 49. Produit d'une martingale et d'une primitive L1

Pour A_t=integrale_0^t U_s ds, le processus A_t M_t-integrale_0^t U_s M_s ds est une martingale lorsque M est bornée et U progressif intégrable en temps-loi.

**Portée :** général, interface actuellement indexée par d.T.

**Hypothèses et limites :** Aucun crochet ou intégrale d'Itô de U n'est supposé ; la borne de M correspond à l'étape localisée.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.martingalePrimitiveProduct_martingale` — [LSV/MartingalePrimitiveProduct.lean:160](LSV/MartingalePrimitiveProduct.lean#L160).

### 50. Extension des tests compacts aux tests lisses localisés

Le problème de martingale pour les tests compacts implique des martingales locales de générateur pour les tests lisses non bornés, via des sorties spatiales explicites.

**Portée :** réutilisable pour les problèmes de martingale plans.

**Hypothèses et limites :** Générateur plan à coefficients boréliens, avec budgets d'occupation des tests compacts. Ne constitue pas à lui seul un principe de superposition.

**Énoncés vérifiés :**

- `LSV.OriginalLSVCoefficientValues.planar_smooth_generator_local_martingale_of_compact_tests` — [LSV/PlanarCompactTestLocalization.lean:167](LSV/PlanarCompactTestLocalization.lean#L167).

### 51. Tension des chemins par le quatrième moment

Une loi initiale commune quelconque et une borne uniforme E|X_t-X_s|^4<=C|t-s|² donnent la tension dans l'espace des chemins continus.

**Portée :** général.

**Hypothèses et limites :** Version réelle sur [0,1] ; aucune intégrabilité de la loi initiale n'est demandée.

**Énoncés vérifiés :**

- `LSV.continuousPath_isTight_of_fourth_moment` — [LSV/ContinuousPathMomentTightness.lean:102](LSV/ContinuousPathMomentTightness.lean#L102).

### 52. Tension par approximation uniforme en probabilité

Une famille uniformément approchable en probabilité par des familles tendues est elle-même tendue dans un espace métrique complet.

**Portée :** général.

**Hypothèses et limites :** La complétude de l'espace cible et les quantificateurs uniformes sur la famille font partie de l'énoncé.

**Énoncés vérifiés :**

- `LSV.isTight_of_uniform_approximation_in_probability` — [LSV/TightnessUniformApproximation.lean:42](LSV/TightnessUniformApproximation.lean#L42).

### 53. Martingale locale positive d'espérance constante

Une martingale locale non négative, intégrable aux temps déterministes, est une surmartingale ; si son espérance est constante, c'est une vraie martingale.

**Portée :** général.

**Hypothèses et limites :** Les intégrabilités et l'adaptation sont explicites. Aucun critère de Novikov n'est utilisé.

**Énoncés vérifiés :**

- `LSV.nonnegative_local_martingale_supermartingale` — [LSV/NonnegativeLocalSupermartingale.lean:15](LSV/NonnegativeLocalSupermartingale.lean#L15).

- `LSV.nonnegative_local_martingale_of_constant_expectation` — [LSV/NonnegativeLocalSupermartingale.lean:81](LSV/NonnegativeLocalSupermartingale.lean#L81).

### 54. Ajout d'une variable initiale et changement de version

Ajouter une variable initiale intégrable, mesurable au temps zéro, préserve la propriété de martingale locale, en traitant les localisateurs éventuellement nuls.

**Portée :** général.

**Hypothèses et limites :** Le transfert à une version indistinguable adaptée et continue est aussi prouvé dans LocalMartingaleIndistinguishable ; son énoncé actuel suppose le départ nul.

**Énoncés vérifiés :**

- `LSV.local_martingale_add_initial` — [LSV/LocalMartingaleInitialShift.lean:13](LSV/LocalMartingaleInitialShift.lean#L13).

### 55. Loi du chemin brownien et indépendance de l'état initial

La variable initiale mesurable au temps zéro est indépendante du chemin brownien entier. Deux couples état initial/Brownien admissibles ont la même loi jointe lorsque leurs lois initiales coïncident.

**Portée :** général sur horizon fini.

**Hypothèses et limites :** Le Brownien est relatif à la filtration indiquée et on utilise ses versions à valeurs dans les chemins continus. L'indépendance est une conclusion, sans hypothèse de moment initial.

**Énoncés vérifiés :**

- `LSV.FiniteHorizonBrownian.indep_initial_path` — [LSV/BrownianInputLaw.lean:30](LSV/BrownianInputLaw.lean#L30).

- `LSV.FiniteHorizonBrownian.input_identDistrib` — [LSV/BrownianInputLaw.lean:40](LSV/BrownianInputLaw.lean#L40).

## Ce qui n'est pas compté comme un résultat supplémentaire acquis

- Une structure décrivant un Brownien, une solution ou un budget ne prouve
  pas son existence. Les entrées ci-dessus pointent vers des théorèmes, pas
  seulement vers des définitions.
- Le dossier ne fournit pas, à ce stade, un terminal complet pour toutes
  les branches Heston/E2/variance singulière du livre. Les lemmes algébriques
  portant les exposants correspondants ne sont pas comptés comme ces théorèmes.
- L'existence forte et l'unicité scalaires ne sont pas une preuve de
  l'existence forte ou de l'unicité du système LSV non linéaire.
- La construction d'un pas de Fourier n'est ni une preuve de convergence de
  Newton, ni un taux d'erreur calculable de l'algorithme de calibration.
- La reconstruction brownienne à partir de conducteurs locaux est une
  implication démontrée avec ces conducteurs en entrée. Leur existence pour
  le modèle G0 provient du terminal principal, exclu de cette sélection.
- Les commandes d'axiomes contrôlent les dépendances logiques, pas une
  comparaison exhaustive aux bibliothèques existantes ou à la littérature.

## Candidats à extraire en premier

Les cinq familles les plus simples à isoler techniquement sont les produits
pondérés non bornés, la convergence forte des racines, le transport de
l'espérance conditionnelle par la loi, le critère de tension par approximation
en probabilité et le passage d'une martingale locale non négative à une vraie
martingale d'espérance constante. Leurs énoncés sont déjà génériques.

Les représentants BV, la règle de chaîne faible pour les racines et la
caractérisation de Lévy ont un intérêt plus important comme ensembles de
preuves ; leur extraction demanderait davantage de travail sur les espaces,
les tests faibles, les horizons et les filtrations. Tout projet de contribution
à Mathlib doit commencer par une recherche des résultats équivalents existants.


## Validation

La commande `lake build LSV.FormalizedResultsInventoryAudit` a terminé avec succès
(5569 tâches, dépendances comprises). Les **71 énoncés représentatifs** des
**55 familles** ont été contrôlés par `#print axioms` : leurs seules dépendances
axiomatiques sont `propext`, `Classical.choice` et `Quot.sound`.
Aucun `sorryAx` ni axiome mathématique ajouté n'apparaît dans ces dépendances.

Le [rapport de contrôle](FORMALIZED_RESULTS_AUDIT.json) fournit les noms qualifiés,
les positions dans les sources, les axiomes et les empreintes des fichiers.
Ce contrôle porte sur les représentants sélectionnés ; il ne constitue pas un
audit individuel des 6098 déclarations de l'index textuel.
