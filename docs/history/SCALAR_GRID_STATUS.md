> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Grilles issues de l'équation scalaire : état vérifié

Sur un tore fixé et au stade auxiliaire lisse, on définit réellement

    bar a[k](../../x) = integral_[t[k-1],t[k]] a(s,x)q(s,x) ds
                  / (tau * q(t[k],x)).

La différentiation sous l'intégrale est prouvée deux fois en x. Le théorème
fondamental de l'analyse en temps donne alors exactement

    (q(t[k])-q(t[k-1])) / tau = scalarForward(bar a[k], q(t[k])).

La conservation de masse de q est déduite de son équation scalaire et de la
périodicité du flux et de sa dérivée. Elle n'est plus un invariant séparé
supposé à chaque point de grille. À partir d'une seule densité jointe
INITIALE de masse un, le théorème d'existence des systèmes finis construit
ainsi une grille complète de densités jointes positives, avec les bonnes
marginales et l'inégalité d'entropie à chaque étape.

Les bornes compactes et la périodicité de la courbe scalaire impliquent
l'ellipticité uniforme des coefficients bar a[k], indépendamment de N.
Un contrôle dérivé de la dérivée temporelle du flux aq donne aussi

    |bar a[k](../../x) - a(t[k],x)| <= C * T/N,

uniformément en k et x. La convergence uniforme est explicitement prouvée.
Ce contrôle porte sur les coefficients de l'étape lisse fixée, pas sur
l'erreur d'un algorithme de calibration sous les hypothèses originales.

Fichiers : ScalarTimeAveraging, ScalarCurveGrid, ScalarAveragedBounds,
ScalarAveragingConsistency dans LSV/.

La solution scalaire lisse est encore une donnée indépendante de cette étape.
Il faut construire les approximations scalaires à partir des coefficients
originaux, instancier les estimations uniformes maintenant prouvées pour les dérivées
spatiales et les sources (voir GRID_ENERGY_STATUS.md), puis prouver compacité
et limites du schéma, et enfin la reconstruction probabiliste. L'existence
faible complète sous les hypothèses du livre n'est pas encore formalisée.
