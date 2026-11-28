> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite vérifiée : [moments conditionnels aux exposants réels](CONDITIONAL_POWER_BUDGETS_STATUS.md).

# Marginale autonome du facteur et transfert des budgets scalaires

## Identité de la marginale réellement construite

`torusFactorLaw` est la seconde projection de la MÊME courbe de lois jointe.
Sa continuité étroite et sa loi initiale sont prouvées. Aucune loi de facteur
indépendante et aucune unicité de l'équation scalaire ne sont supposées.
Les intégrales réelles et les intégrales non négatives contre cette marginale
sont identifiées à celles contre la loi jointe. Pour les intégrales non
négatives, les valeurs infinies sont admises et aucune finitude n'est cachée.

L'inverse borélien du rectangle est aussi prouvé inverse À DROITE sur tout le
tore; la projection rectangulaire est donc surjective. Deux fonctions sur le
tore ayant le même relevé sont égales. Cela permet de remplacer le test
spatial descendu par le test explicite de la seule coordonnée facteur.

## Fermeture du générateur scalaire

Les dérivées partielles d'un test phi(x,y)=chi(y) sont calculées à partir des
vraies dérivées de Fréchet et des dérivées de sections. Les termes de prix
et le terme mixte s'annulent. Le générateur joint construit devient:

    eta(t,y)^2 chi''(y)/2 + b(t,y) chi'(y).

`actual_factor_law_weak_equation` transporte alors l'équation faible jointe
sur la marginale du facteur. Les tests sont des fonctions continues du
cercle dont le relevé en coordonnées PHYSIQUES y est lisse; les facteurs de
normalisation Ly sont donc incorporés dans ce relevé et ses dérivées.

## Budgets non négatifs et constantes exactes

`factorLaw_nonnegative_budget_transfer` et
`factorLaw_physical_envelope_transfer` donnent l'égalité des intégrales en
temps des moments scalaires avec l'intégrale pondérée par la même densité p.
Les enveloppes peuvent être boréliennes, non bornées et non périodiques en
y. Leur transfert utilise l'inverse rectangulaire presque partout, avec les
bords droits explicitement négligeables.

`scalar_envelope_implies_joint_integrability` déduit une VRAIE intégrabilité
jointe de la finitude du budget scalaire non négatif. Il ne suppose pas le
produit joint déjà intégrable.

`scalar_envelope_joint_integral_bound` conserve exactement la constante B du
budget scalaire. Cela prépare le transfert des enveloppes de flux et de
source dans les estimations uniformes du théorème général.

## Distinction essentielle pour les hypothèses du livre

Le stade est toujours le tore fixé lisse. Une solution de Fokker--Planck
scalaire n'est PAS encore déclarée être une solution d'EDS scalaire globale.
La formulation de M2--M4 portant sur TOUTE solution faible scalaire d'EDS ne
peut donc pas encore être invoquée automatiquement. Il reste à reconstruire
les processus correspondants, ou à prouver directement les budgets pour les
marginales d'approximation puis les passer aux limites requises.

Les moments conditionnels issus de M3, l'entrée uniforme d'entropie sous
source seulement intégrable M4, les limites externes et les plages originales
positives/singulières restent à raccorder. La construction scalaire Borel et
la reconstruction stochastique complète demeurent ouvertes. Le théorème
principal original n'est pas terminé.

## Vérification

Compilation complète: 4003 tâches réussies. Audit de 1198 racines LSV et
4 racines Brouwer importées, soit 1202 entrées. Seuls propext,
Classical.choice et Quot.sound sont utilisés. Aucun sorry/admit ni axiome
analytique ajouté. Journaux: verification/*autonomous-factor-law.txt.
Les sources du livre sont inchangées; l'objectif reste actif.
