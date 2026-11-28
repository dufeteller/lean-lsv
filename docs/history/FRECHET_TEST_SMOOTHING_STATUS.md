> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Jalon suivant : [équation faible pour tous les tests spatiaux lisses et existence de la densité](PERIODIC_OCCUPATION_WEAK_STATUS.md).

# Dérivées de Fréchet et lissage uniforme C2 des tests

## Raccord différentiel fermé

`hasFDerivAt_rectangle_parameter` prouve la différentiation de Fréchet d'une
intégrale sur le rectangle spatial réel. La borne locale intégrable de la dérivée
est déduite de sa continuité sur une boule fermée compacte multipliée par le
rectangle. Elle n'est pas une hypothèse supplémentaire du modèle.

`periodicSpatialConvolution_differentiableAt` applique ce résultat à la
convolution périodique, en plaçant la dérivée sur le test lisse traduit. Le noyau
reste seulement continu et périodique. Aucun dérivé du noyau triangulaire n'est
requis. `partialX_periodicSpatialConvolution` et
`partialY_periodicSpatialConvolution` raccordent les dérivées de coordonnées
précédentes à `fderiv`, donc aux véritables dérivées du générateur.
`second_partials_periodicSpatialConvolution` traite les dérivées secondes et
mixtes par itération sur les dérivées du test lisse.

## Approximation uniforme effective, par lissage

- Une fonction continue périodique est globalement bornée par descente au tore
  compact. Cette borne est appliquée aux dérivées réelles du test.
- Le théorème fondamental du calcul fournit un module de translation global.
  La périodicité remplace chaque déplacement par son représentant court ; le
  contrôle utilise les vraies distances dans les deux cercles physiques.
- Le noyau positif `periodicProductKernel`, dont la masse de Lebesgue vaut un,
  donne une erreur ponctuelle uniforme au plus `2*r*C`, avec C dérivé du test.
- `spatialTestJet` regroupe phi, phi_x, phi_y, phi_xx, phi_xy, phi_yy. Les six
  sont lisses et périodiques. Le lissage commute avec leurs vraies dérivées.
- `smooth_periodic_test_jet_smoothing_bound` construit un seul C pour lequel
  les six erreurs uniformes sont au plus `2*r*C`, simultanément pour tout r>0.

Ces assertions ne demandent ni borne de densité limite ni nouvelle hypothèse
sur les coefficients du théorème du livre.

## Reste de l'extension des tests

Le lissage obtenu n'est PAS encore une suite de polynômes de Fourier dont
l'identité faible découle des modes déjà vérifiés. Il reste à remplacer les
noyaux par de véritables noyaux de Fourier finis, contrôler l'erreur uniforme
sur tous les champs du test, démontrer l'identité pour leurs combinaisons
finies et appliquer le lemme de fermeture. La densité C0 de Fourier à elle seule
ne remplace pas ces raccords.

La courbe continue de lois, les limites avec les hypothèses originales du livre
et la reconstruction probabiliste restent également à faire. Le théorème
principal n'est pas annoncé comme entièrement démontré.
