> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Estimations uniformes des grilles effectivement construites

Cette étape concerne le tore fixé et les coefficients auxiliaires lissés.
Le théorème principal nouveau est :

    SmoothPeriodicScalarCurve.finite_fourier_grid_uniform_energy

Il part d'une courbe scalaire indépendante, d'une densité jointe initiale
lisse de masse un, et de la régularité jointe des coefficients auxiliaires
lissés. Il construit D et les coefficients de Fourier c pour toute grille,
tout nombre de modes et tout paramètre de pénalisation strictement positif.
Les mêmes D,c satisfont les équations finies, les marginales exactes et
les estimations d'énergie. Aucune solution jointe à temps positif, aucune
borne de source ou borne d'énergie n'est incluse dans les données.

## Estimations déduites

- La moyenne temporelle commute avec les deux premières dérivées en prix.
- L'identité exacte bar a * q_endpoint = moyenne(aq), dérivée deux fois,
  donne des bornes C2 indépendantes de la grille.
- Le score scalaire et le champ (bar a_x + bar a + bar a*S)^2/bar a
  sont uniformément bornés, sans utiliser les densités jointes.
- La régularité des dérivées spatiales des coefficients dépendant du temps
  est dérivée de leur régularité primitive jointe. Elle donne par compacité
  les enveloppes de V, 1/V, du champ logarithmique en prix et des sources
  k^2 + (b/eta-eta_y)^2.
- Ces enveloppes et les bornes scalaires donnent une même constante G
  pour les sources de tous les candidats et de toutes les étapes résolues.
- La sommation des inégalités des étapes construites donne

    E_k <= E_initial + T*G,

    sum_k tau*kappa*H4(z_k)
    + sum_k tau*(1-rhoStar)*D_k/8
       <= E_initial + log(Ly) + T*G.

La borne inférieure de l'entropie est justifiée par la masse scalaire un
et la mesure de Lebesgue non normalisée du tore. Les termes pénalisés et
les équations utilisent les mêmes coefficients c_k.

## Portée et travaux restants

Toutes ces constantes sont indépendantes de N, du nombre de modes et de
kappa. Elles peuvent dépendre du tore et des coefficients lissés fixés.
Elles ne sont pas annoncées uniformes pour l'épuisement de l'espace ou les
classes positives/singulières.

La courbe scalaire lisse et la famille primitive de coefficients lissés
restent des données de cette étape auxiliaire. Leur construction à partir
des hypothèses originales du livre est encore à instancier. Les bornes
ci-dessus fournissent maintenant les estimations de Fisher, de gradients
L1 et de translations spatiales des mêmes trajectoires (voir
GRID_SPATIAL_STATUS.md). Les translations temporelles, la compacité
espace-temps et le passage à la limite du schéma restent à prouver. Le passage aux tores croissants et la reconstruction probabiliste
restent également ouverts. Le théorème complet n'est pas déclaré acquis.
