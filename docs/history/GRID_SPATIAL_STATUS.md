> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Contrôle spatial des trajectoires finies construites

Le théorème d'assemblage courant est
`SmoothPeriodicScalarCurve.finite_fourier_trajectories_spatial_control`.
Il construit, pour toute grille, tout nombre de modes et tout paramètre de
pénalisation positif, une même trajectoire finie avec ses coefficients,
identités résiduelles, marginales, masses, entropies et bornes d'énergie.
Les estimations de gradients et de translations ne concernent pas une
famille différente choisie indépendamment.

## Chaîne vérifiée

1. L'annulation réelle de la moyenne conditionnelle de f donne l'expansion
   intégrale de p(f-m)^2, donc son contrôle de l'énergie non centrée pf^2.
2. Les bornes de V et de 1/V donnent une borne de l'inverse du poids w,
   sans borne sur p. Avec l'ellipticité locale auxiliaire, la dissipation
   contrôle l'énergie pf^2.
3. Le score scalaire déjà dérivé permet d'obtenir la Fisher en prix ; la
   borne inférieure de la diffusion factorielle auxiliaire donne celle en
   facteur. Pour chaque candidat réel, Fisher_x+Fisher_y <= K*D+C.
4. Les constantes K,C sont déduites par compacité des seuls coefficients
   lissés et de la courbe scalaire. Elles sont indépendantes de N,m,kappa.
5. La somme de Fisher des trajectoires effectivement construites est
   bornée par une constante B indépendante de N,m,kappa.
6. Cauchy--Schwarz sur le rectangle donne les normes L1 des dérivées :

       sum_i tau * gradientL1(p_i)^2 <= 2*B.

7. FTC sur le segment [0,1], Fubini et l'invariance périodique de l'intégrale
   donnent l'estimation L1 de translation pour les deux signes de chaque
   déplacement. La sommation en temps, avec les vraies longueurs de pas,
   donne pour tout h=(hx,hy)

       [sum_i tau * integral |p_i(z+h)-p_i(z)|]^2
           <= 2*T*B*(|hx|+|hy|)^2.

Les différences p_i(z+h)-p_i(z), les dérivées et les intégrales sont les
objets effectivement définis, non des normes/identités fournies en entrée.
Les densités finies sont positives ; aucune borne inférieure uniforme de
ces densités n'est utilisée dans les constantes de ces estimations.

## Limites du résultat

Il s'agit du volet spatial nécessaire à la compacité sur le tore fixé,
pas encore d'un théorème de compacité espace-temps. Le contrôle des translations temporelles des moments dans les espaces
finis est maintenant vérifié (voir GRID_MOMENT_TIME_STATUS.md). Les
estimations de projection/densité des tests, le passage au contrôle
espace-temps des densités, l'extraction d'une sous-suite commune et le
passage à l'équation non linéaire restent à formaliser.

La courbe scalaire lisse et les coefficients auxiliaires lissés restent à
construire à partir des hypothèses originales. Les constantes de cette
étape peuvent dépendre du tore et de l'approximation de coefficients fixée.
Aucune uniformité pour les classes singulières/positives dans la limite
extérieure n'est affirmée ici. Le théorème global d'existence faible et la
reconstruction probabiliste restent ouverts.
