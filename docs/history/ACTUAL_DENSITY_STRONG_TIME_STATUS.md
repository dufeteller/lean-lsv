> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

> Suite : voir `SELECTED_DENSITY_COMPACTNESS_STATUS.md` pour la sélection
> commune et les approximations finies, sans annonce prématurée de compacité.

# Retrait du lissage spatial et contrôle temporel fort

Cette étape concerne la famille finie effectivement construite sur un tore fixé,
avec les coefficients auxiliaires lisses. Elle ne constitue pas encore une
preuve du théorème d'existence faible du livre.

## Résultats nouveaux

- Construction explicite de noyaux triangulaires périodiques, continus,
  positifs, de masse un pour les périodes de Lebesgue non normalisées.
  La positivité du normalisateur est démontrée par continuité et sa valeur
  en zéro. La localisation utilise les vraies normes des cercles physiques.
- Changement de variables périodique et commutation de la convolution,
  puis Fubini entre les deux rectangles. Les intégrabilités sont dérivées
  de la continuité sur les domaines compacts.
- Pour chaque densité lisse de la construction, erreur spatiale de lissage
  <= 2 r ||grad p||_1. Pour la densité constante par cellules temporelles,
  erreur espace-temps <= 2 r somme(tau ||grad p_i||_1), puis
  <= 2 r (T + 2 B + 1), où B est le budget de Fisher déjà obtenu.
- `actual_density_strong_time_control` retire la convolution du contrôle
  temporel: pour tout epsilon > 0, il existe C >= 0, puis un seuil Fourier,
  tels que l'intégrale espace-temps de |pbar(t+h)-pbar(t)| soit <= epsilon+h C.
  La densité est prolongée par zéro en temps; les bords sont donc inclus.
- `actual_density_strong_time_modulus` donne le module de petite translation
  des densités elles-mêmes. Les choix précèdent N, kappa et la trajectoire.
- `actual_density_two_budget_family` reconstruit une famille commune portant
  simultanément les budgets H4 et Fisher utilisés; ces budgets ne sont pas
  des hypothèses supplémentaires sur le modèle.

## Ce qui reste à démontrer

Il faut encore fermer le critère de compacité forte, extraire une sous-suite
commune et passer dans les équations et leurs termes non linéaires. L'existence
périodique limite n'est pas annoncée comme acquise par ce seul contrôle des
translations. Les limites de coefficients/tores croissants, le traitement des
classes originales aux plages annoncées et la reconstruction stochastique
restent dans l'objectif complet. Le livre n'a pas été modifié.
