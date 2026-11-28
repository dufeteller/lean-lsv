> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Jalon suivant : [équation temporelle et résidu](ACTUAL_TEMPORAL_RESIDUAL_STATUS.md).

# Les quatre flux et le générateur testé : raccordement vérifié

## Même objet limite construit

`StrongDensityLimit` regroupe uniquement une extraction strictement croissante,
la convergence forte des vraies densités, la positivité, le support temporel et
la masse espace-temps déjà démontrés. Son existence est prouvée pour chaque
famille sélectionnée. La structure ne contient ni équation faible, ni
convergence des flux, ni solution stochastique supposées.

## Résultats nouveaux sur le tore auxiliaire lisse

- Les trois autres flux du générateur ont maintenant leur convergence L1:
  prix a Vp/M, diffusion factorielle eta^2 p et dérive factorielle b p.
  La même densité et la même extraction que pour le flux mixte sont utilisées.
- Les produits reconstruits sont exactement P,H,J des systèmes finis résolus
  sur chaque cellule temporelle. Le coefficient de prix moyenné est inclus.
- L'intégrabilité de chaque flux approximant est établie pour tous les membres
  de la suite, y compris avant les seuils asymptotiques. Une intégrale réelle
  d'un objet non intégrable n'est donc jamais utilisée pour justifier une limite.
- Les tests continus temps-espace sont bornés sur le cylindre par compacité.
  Leur borne et l'intégrabilité des produits sont dérivées. Les quatre
  convergences fortes donnent la convergence de leur somme testée.
- Pour beta continue et phi spatialement lisse, les poids sont exactement
  beta*(phi_xx-phi_x)/2, beta*phi_xy, beta*phi_yy/2 et beta*phi_y.
  Le signe de la dérive du logarithme du prix est ainsi conservé.
- `associated_generator_kernel_equals_finite` identifie cette somme au vrai
  `weakTestKernel` de chaque cellule. `finite_generator_pairing_tendsto`
  passe cette expression intégrale complète à la limite.

## Limite précise du jalon

Il s'agit du passage à la limite du membre générateur testé, PAS encore de
l'équation faible. Pour relier ce noyau à l'opérateur par intégration par parties
sur le tore, les tests spatiaux devront être périodiques, comme dans les
lemmes déjà vérifiés. L'énoncé de convergence du noyau seul n'a pas besoin
de cette restriction et ne prétend pas supprimer les termes de bord pour un
test non périodique.

Il reste à passer la partie temporelle du schéma et la pénalisation, conserver
la trace initiale et obtenir l'identité faible pour une classe complète de
tests. La courbe de lois et les limites externes aux hypothèses du livre,
avec leurs classes et exposants inchangés, puis la reconstruction stochastique
restent dans l'objectif complet. Le livre n'a pas été modifié.
