> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

> Étape suivante achevée : la compacité forte et une sous-suite commune
> sont désormais vérifiées. Voir `ACTUAL_DENSITY_STRONG_COMPACTNESS_STATUS.md`.
> Le texte ci-dessous conserve le jalon précédent comme historique.

# Suite commune et approximations finies avant la compacité forte

## Étape vérifiée

Une suite de solutions finies est réellement sélectionnée, avec N=n+1,
m=n et kappa=1/(n+1). Son existence découle des systèmes résolus et des
estimations simultanées précédentes. Le pas de temps et la pénalisation
tendent vers zéro. La structure ne suppose ni convergence, ni solution limite.

Cette même suite possède:
- les budgets H4 et Fisher communs;
- de véritables densités espace-temps intégrables, positives, nulles hors
  de (0,T], dont la norme L1 est T;
- le contrôle spatial périodique et le module temporel fort déjà démontrés;
- l'approximation uniforme en L1 par un seul opérateur spatial de rang fini
  à chaque tolérance, choisi avant les trajectoires, sans convolution résiduelle.

Les densités sont placées dans le vrai espace L1 de la mesure produit.
Leur distance métrique y est exactement l'intégrale de la différence absolue.

## Approximation temporelle construite

Déplacer un saut de a à b coûte exactement |a-b| fois la valeur absolue du
saut dans L1 en temps. Pour les interpolants finis, déplacer chaque saut vers
un des M centres fixes donne une erreur <= delta fois la variation totale.
L'appartenance du chemin approché à l'espace des M fonctions de saut fixes
est démontrée en regroupant les coefficients. Chaque coefficient regroupé
est borné par la variation totale initiale.

Les centres sont construits par la compacité d'un intervalle réel, avant de
choisir N ou les temps de saut. Le résultat est ensuite instancié aux vrais
moments des densités finies: aucune propriété d'approximation temporelle
n'est supposée. Cette dernière estimation conserve la variation effective
comme facteur; les bornes uniformes des tests admissibles sont disponibles
séparément et restent à combiner pour fermer la compacité.

## Limites de cette étape

La sous-suite fortement convergente n'est PAS encore extraite. Il faut fermer
le raccordement entre les approximations temporelles, les coefficients bornés
et la précompacité dans L1, puis identifier la limite dans les équations.
L'existence périodique limite, les limites originales du théorème général
et la reconstruction stochastique restent dans l'objectif. Les hypothèses
originales ne sont pas remplacées par celles du stade auxiliaire lisse.
Le livre n'a pas été modifié; le théorème complet n'est pas annoncé achevé.
