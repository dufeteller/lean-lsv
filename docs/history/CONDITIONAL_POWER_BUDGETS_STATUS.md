> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite : [PRIMITIVE_HOLDER_STATUS.md](PRIMITIVE_HOLDER_STATUS.md).

# Moments conditionnels aux exposants réels et quotients calibrés

## Nouveaux résultats probabilistes

Pour toute loi de probabilité et toute variance positive intégrable V, on
prouve:

- l'intégrabilité du premier moment à partir d'un moment d'ordre beta >= 1;
- la positivité de la moyenne M;
- 1/M <= E[1/V], par une inégalité tangente dérivée d'un carré positif;
- M^beta <= E[V^beta] et (1/M)^beta <= E[(1/V)^beta].

L'intégrabilité du premier moment inverse utilisée dans la preuve est
DÉDUITE du moment inverse d'ordre beta. Aucun moment carré ni aucune borne
inférieure uniforme sur V ou M n'est requis. Le cas beta proche de un n'est
pas remplacé par beta=2.

Les deux moments des quotients V/M et M/V sont ensuite contrôlés par
E[V^beta] E[(1/V)^beta], avec leurs intégrabilités démontrées à partir de ces
moments primitifs. Ce sont des intégrales effectives, pas des hypothèses de
Jensen ou des estimations conditionnelles supposées.

## Construction de la loi conditionnelle

`normalizedDensityMeasure` est la mesure withDensity(p/q) sur l'espace du
facteur. Sa propriété de probabilité est déduite de p>=0, integral(p)=q>0.
Ses formules d'intégration et d'intégrabilité sont démontrées. On en déduit
les deux Jensen conditionnelles pour des puissances RÉELLES beta >= 1 et
les bornes des quotients calibrés sous cette même probabilité construite.

## Instanciation dans la construction LSV existante

`actual_conditional_mean_power_integral` et
`actual_conditional_inverse_mean_power_integral` utilisent la MÊME densité
limite, le MÊME moment conditionnel et la marginale prescrite déjà construits.
Elles prouvent, sur le cylindre actif:

    integral q M^beta <= integral V^beta p,
    integral q (1/M)^beta <= integral (1/V)^beta p.

L'intégrabilité du membre de gauche est une CONCLUSION. Les moments primitifs
nécessaires sont dérivés sur le tore fixé lisse par les vrais produits
continus de coefficients et la densité L1. Les constantes de ces preuves de
finitude peuvent dépendre du tore; les INÉGALITÉS affichées ont constante un.
Les bornes uniformes éventuelles doivent venir des budgets scalaires primitifs.

## Limites exactes

Le produit des moments conditionnels contrôlant V/M n'est pas encore intégré
avec les exposants conjugués A_beta,B_beta de M3. Les présentes Jensen ne
ferment donc PAS à elles seules le budget conditionnel UNIFORME M3. Cette
étape de Hölder et l'estimation de K restent à raccorder.

Restent également l'entrée d'entropie sous la source M4 seulement intégrable,
la construction scalaire Borel et les scores, les limites externes et plages
positives/singulières originales, la superposition et les processus, la
reconstruction brownienne et la vraie martingale. Les lois scalaires faibles
Fokker--Planck ne sont toujours pas silencieusement identifiées aux solutions
d'EDS globales quantifiées dans M2--M4.

Le théorème principal original reste actif et incomplet. Le livre n'est pas
modifié et aucun cas borné ne lui est substitué.

## Vérification

Compilation complète: 4010 tâches réussies. Audit de 1213 racines LSV et
4 racines Brouwer, soit 1217 entrées. Seuls propext, Classical.choice et
Quot.sound sont utilisés. Aucun sorry/admit ni axiome analytique ajouté.
Journaux: verification/*conditional-power-budgets.txt.
