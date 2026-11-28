> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Contrôle temporel des moments des mêmes trajectoires

Théorème d'assemblage :
`SmoothPeriodicScalarCurve.finite_fourier_trajectories_space_and_moment_time_control`.

Il construit UNE trajectoire pour chaque N,m,kappa, qui porte simultanément
les équations finies, les coefficients de Fourier, les marginales exactes,
les énergies, Fisher/gradients, les translations spatiales et le contrôle
ci-dessous pour tous les tests finis disponibles.

## Chaîne vérifiée

- Le produit scalaire H4 est l'intégrale des vrais produits de dérivées.
  Cauchy--Schwarz est prouvée composante par composante et sur la somme
  d'indices. La pénalisation cumulée contre un test fixé satisfait

      [sum_i tau*kappa*abs(H4Pairing(phi,z_i))]^2
          <= kappa*T*H4Energy(phi)*R.

  Sa convergence vers zéro est prouvée pour des grilles et espaces finis
  variables, kappa tendant vers zéro, sous la borne d'énergie déjà obtenue.

- Chaque résidu vectoriel nul implique l'équation faible intégrée contre
  TOUT test du vrai espace fini engendré. Elle donne l'identité exacte
  d'incrément des moments de densité, avec le signe et le facteur de la
  pénalisation.

- La calibration et les enveloppes scalaires/de coefficients donnent une
  borne de la paire générateur/test, indépendante de la densité jointe.
  Les bornes du test sont déduites par compacité de ses vraies dérivées.

- La variation totale des moments est uniformément bornée pour
  0<kappa<=1. L'interpolant est défini avec ses sauts effectivement calculés.
  Une preuve télescopique vérifie qu'il égale le moment de D_{i+1} sur la
  cellule (i*tau,(i+1)*tau]. Il a des queues constantes hors du temps utile.

- La différence de deux fonctions de saut est l'indicatrice de l'intervalle
  traversé. Son intégrale est calculée, puis les sauts sont sommés. Pour
  chaque test phi fixé, on obtient pour h>=0

      integral_R abs(M_phi(t+h)-M_phi(t)) dt <= h*C_phi.

  C_phi est choisi AVANT N,m,kappa et la trajectoire. Aucun contrôle de
  translation temporelle n'est fourni comme hypothèse indépendante.

## Portée exacte

Les tests considérés sont les fonctions lisses périodiques de moyenne
factorielle nulle qui appartiennent à l'espace de Fourier choisi. La
condition d'appartenance est explicite. Les modes scalaires indépendants
du facteur doivent encore être raccordés à la marginale scalaire.

C'est un contrôle temporel L1 des MOMENTS testés, pas encore une borne de
translation temporelle L1 des DENSITÉS. Il faut formaliser l'approximation
spatiale/densité des tests de Fourier et extraire une sous-suite commune
pour conclure à la compacité forte espace-temps. Le passage aux flux et à
l'équation non linéaire reste également à instancier.

Toutes les constantes portent ici sur un tore et une approximation lisse
fixés. La construction scalaire et le lissage sous les hypothèses originales,
les estimations/limites extérieures et la reconstruction probabiliste
restent à fermer. Le théorème global d'existence faible n'est pas annoncé
comme démontré.
