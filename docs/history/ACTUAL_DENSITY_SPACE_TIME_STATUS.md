> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Densité effective en espace-temps et contrôles partagés

Les estimations discrètes sont maintenant raccordées à une densité effective
p_bar(t,x,y), constante sur les cellules temporelles (i tau,(i+1) tau] du schéma,
et prolongée par zéro en temps. Elle est définie à partir des mêmes états
positifs déjà construits; aucune densité limite n'est fournie comme donnée.

## Résultats vérifiés

- `FiniteCellInterpolation.lean` prouve la disjonction et la couverture des
  cellules, la valeur exacte sur chaque cellule, le prolongement nul et
  l'intégrale réelle de l'interpolant : somme tau U_i. Les conventions aux
  extrémités sont traitées, sans masse artificielle à t=0.
- `ActualGridDensity.lean` construit p_bar, sa mesurabilité jointe, sa positivité,
  sa lissité et sa périodicité spatiales à chaque temps. Sa masse spatiale vaut
  un sur (0,T]. Les moments sont ceux de l'interpolant déjà utilisé. Les
  fonctionnelles spatiales nulles sur zéro commutent exactement avec les
  cellules; cette propriété est démontrée par les valeurs effectives, pas
  supposée pour des intégrales non linéaires.
- `GridDensitySpaceTime.lean` applique Fubini avec les vraies mesures de
  Lebesgue rectangulaires. L'intégrabilité de p_bar et son intégrale L1=T sont
  prouvées. L'intégrale espace-temps de la différence spatiale est exactement
  la somme discrète précédente, d'où le contrôle quadratique uniforme
  (integrale |p_bar(t,z+h)-p_bar(t,z)|)^2 <= 2 T B (|h_x|+|h_y|)^2.
- `ZeroExtendedMomentTime.lean` calcule les deux termes de bord du prolongement
  nul. Les différences des indicatrices sont contrôlées par les véritables
  intervalles de franchissement, de longueur h. Pour un moment borné par K,
  l'erreur ajoutée est au plus 2 h K, et non une constante qui persisterait
  lorsque h tend vers zéro.
- `ActualDensityMomentTime.lean` applique ce calcul aux moments effectifs de
  p_bar, avec K dérivé du test continu sur le rectangle compact. Le contrôle
  temporel contre chaque test continu périodique s'applique désormais à la
  densité prolongée par zéro sur toute la droite temporelle.
- `ActualDensityUniformFamily.lean` construit une seule famille portant ces
  densités, leur masse, les translations spatiales et le budget H4 uniforme.
  Le théorème temporel s'applique à ces mêmes trajectoires par ce budget.

## Portée et travail restant

Le stade reste auxiliaire, lisse et sur un tore fixé. Les constantes précèdent
le choix de la grille, de la dimension et de la trajectoire; l'éventuelle
condition sur la dimension pour un test continu est celle déjà démontrée.
Aucune hypothèse du livre n'est renforcée ou remplacée.

Le contrôle temporel porte encore sur chaque MOMENT testé, et non sur la norme
L1 de la différence des densités. Il reste à fermer l'argument de compacité
forte en combinant ce contrôle avec les translations spatiales, extraire une
sous-suite commune et identifier la limite non linéaire. La construction
scalaire d'origine, les limites externes et la reconstruction stochastique
restent également ouvertes. Le théorème complet d'existence faible n'est pas
annoncé comme achevé. Aucun fichier du livre n'a été modifié.
