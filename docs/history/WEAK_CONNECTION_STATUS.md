> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Raccordement faible : état vérifié

Les fichiers `LSV/ActualWeakClosure.lean` et
`LSV/WeakRootWeightedProducts.lean` complètent le raccordement direct suivant.
Tous les champs sont définis par la même densité p :

- A(x) = ∫ V(x,y)p(x,y)dy ; M = A/q ; F = Vp/M ;
- m = (∫ V D dy)/A − S, où D est la dérivée faible de p en x ;
- n = (∫ Vx p dy)/A.

Les dérivées de Vp, A, M et F sont des conclusions des règles faibles de
produit, de marginalisation et de quotient, et non des identités postulées.
Le raccordement donne Mx = M(m+n), ainsi que
Fx − (S+Vx/V−n)F = F(D/p−S−m), presque partout.
Il inclut les zéros de p : l'annulation de D sur ces zéros est prouvée.
Les deux moyennes conditionnelles et l'identité quadratique de dissipation
sont obtenues pour ces mêmes champs.

## Intégrabilités dérivées

Pour r et t conjugués, une estimation de la dérivée de p^(1/r) et le moment
∫p|W|^t donnent ∫|WD| < ∞, par Young et l'identité exacte de la dérivée de
la racine. Le théorème d'assemblage applique cette estimation à W=V puis
W=V/M. La source F(Vx/V)^2 est elle-même dérivée des moments conditionnels
avec les exposants conjugués h et k, sans les remplacer par 2.
Ainsi VD et (Vx p+VD)/M ne sont plus des prémisses indépendantes du théorème
`actual_weak_connection_from_root_budgets`.

Aucune borne inférieure uniforme de M, aucune dérivée faible de M fournie
à l'avance, ni stricte positivité de p n'est utilisée.
L'unicité des dérivées faibles est également prouvée. Elle identifie la
dérivée variationnelle du même F à la formule directe, dès que les
estimations du raccordement direct ont été obtenues.

## Limite exacte de ce résultat

L'assemblage direct demande les moments d'ordre t de V et V/M.
Quand 1<r<2, t>2. Ce sont des estimations à approximation FIXÉE ;
elles ne sont pas annoncées uniformes pour les classes singulières ou
positives du théorème général. Les imposer à la limite renforcerait
potentiellement les hypothèses du livre.

La voie variationnelle déjà vérifiée dans `ActualRootConditionalField.lean`
n'utilise pas ces moments d'ordre t pour construire la dérivée du flux.
Le raccordement complet reste à instancier dans une construction unique :
obtenir les estimations à chaque approximation, identifier les champs,
puis passer à la limite avec les budgets d'origine. Ce document n'affirme
pas que cette instanciation, ni le théorème d'existence faible entier, est
terminée. Aucune hypothèse du livre n'a été modifiée.

Le chantier scalaire temporel est maintenant vérifié :
`ScalarTimeAveraging.lean`, `ScalarCurveGrid.lean`, `ScalarAveragedBounds.lean`
et `ScalarAveragingConsistency.lean` dérivent les grilles à partir d'une
solution scalaire lisse, avec conservation de masse, ellipticité uniforme
et consistance uniforme des coefficients moyennés. La construction de la
solution scalaire sous les hypothèses originales reste ouverte.

## Identification unique du flux faible

`SameFluxWeakIdentification.lean` assemble désormais les budgets de racine,
les règles faibles de produit et quotient et l'unicité de la dérivée faible.
Toute dérivée faible H du flux effectif F=Vp/M est identifiée à la formule
conditionnelle calculée depuis le même p. L'identité centrée et son énergie
sont alors prouvées avec H, y compris aux zéros de p. Aucune formule directe
de dérivée du flux n'est fournie en hypothèse.

Ce résultat reste à approximation fixée : les moments V^t et (V/M)^t
figurent explicitement dans ses budgets. Il ne ferme pas leur instanciation
uniforme pour les facteurs positifs ou la variance singulière. En particulier
il ne permet pas d'annoncer que le raccordement complet sous les seules
hypothèses du livre est achevé.
