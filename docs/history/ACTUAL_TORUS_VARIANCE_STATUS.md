> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite vérifiée : [covariance et générateur complets](FULL_TORUS_GENERATOR_STATUS.md).

# Coordonnées boréliennes et variance effective sur le tore

## Résultats nouvellement vérifiés

Les représentants du tore normalisé sont choisis dans [0,1), puis multipliés
par Lx,Ly. Ce choix est BORÉLIEN, pas continu aux raccords. Il restitue les
coordonnées réelles d'origine sur [0,Lx) x [0,Ly), donc presque partout pour
la mesure rectangulaire de Lebesgue utilisée dans toute la construction.
Les bords droits sont explicitement traités comme ensembles nuls.

Pour tout champ borélien C(t,x,y), `quotientBorelField` définit le champ du
tore par composition avec ces représentants. Son relevé est égal à C presque
partout sous la vraie base d'occupation. Les identités d'intégrales et
l'équivalence d'intégrabilité sont maintenant formulées directement avec C,
sans supposer sa périodicité, sa bornitude ou une convergence supplémentaire.

## Raccordement à la variance effective RÉELLEMENT construite

La mesurabilité de M(t,x), le moment conditionnel du même p, est démontrée
par mesurabilité de p, des coefficients et de l'intégrale en y. Elle n'est
pas ajoutée en hypothèse. La positivité presque partout de M avait déjà
été déduite de la marginale prescrite et de la convergence du produit Vp.

On définit Mplus=M sur {M>0}, Mplus=1 ailleurs. Cette complétion est positive
partout et borélienne. L'égalité Mplus=M est prouvée presque partout sous la
mesure de prix active. Aucun seuil positif uniforme, paramètre epsilon ou
régularisation du dénominateur n'est introduit.

La variance effective rectangulaire a(t,x)V(t,x,y)/Mplus(t,x) est donc
borélienne et strictement positive. Sa multiplication par la densité est
égale presque partout au flux de prix déjà identifié par la construction.
Son intégrabilité pondérée est DÉDUITE de l'intégrabilité de ce flux, avec
réassociation des coordonnées et égalité presque partout des mesures de
temps [0,T] et (0,T].

`torusEffectiveVariance` transporte exactement ce coefficient au tore.
Sa mesurabilité, sa stricte positivité et son intégrabilité contre la mesure
d'occupation de la courbe de lois sont prouvées. Cette dernière propriété
n'est pas fournie comme nouvelle hypothèse.

## Ce qui n'est pas encore fermé

Le générateur complet sur le tore nécessite encore le raccordement du drift
du facteur, de sa variance et du terme mixte, la covariance et les dérivées
des tests. La superposition et les processus ne sont pas construits.

La portée demeure le stade auxiliaire lisse sur tore fixé avec courbe
scalaire indépendante fournie. La construction scalaire Borel, les limites
externes aux hypothèses et plages du livre, les applications positives et
singulières, la reconstruction brownienne et la martingale restent ouvertes.
Le théorème principal original n'est pas revendiqué comme terminé.

## Vérification

Compilation complète: 3993 tâches réussies. Audit de 1156 racines LSV et
4 racines Brouwer, soit 1160 entrées. Seuls propext, Classical.choice et
Quot.sound sont utilisés. Aucun sorry/admit ni axiome analytique ajouté.
Journaux: verification/*actual-torus-variance.txt. Sources du livre inchangées.
