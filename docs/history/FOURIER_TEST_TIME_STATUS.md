> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Contrôle temporel de tous les polynômes de Fourier réels

À l'étape auxiliaire lisse sur un tore fixé, le contrôle temporel des moments
porte désormais sur tout polynôme trigonométrique réel fixé, modes scalaires
compris. Les mesures des périodes restent les mesures de Lebesgue non normalisées.

- `RealFourierExhaustion.lean` prouve l'inclusion des boîtes de fréquences,
  leur monotonie et la présence éventuelle de tout mode non scalaire, avec
  les fréquences négatives traitées par la parité des sinus et cosinus.
- `ScalarMomentTimeControl.lean` identifie le moment d'un test en x seul
  à son intégrale contre la marginale exacte q. La lissité scalaire sur le
  cylindre compact fournit une constante de Lipschitz choisie avant la grille
  et la trajectoire; elle donne la variation discrète et les translations L1.
- `AllFourierMomentControl.lean` combine les modes scalaires et les tests
  effectifs des équations finies. Le budget H4 restant explicite est celui
  déjà prouvé pour la même famille construite, pas un résidu supposé petit.
- `MomentTestLinearity.lean` démontre la linéarité réelle des moments et de
  leur interpolant à partir des intégrales effectives.
- `FourierPolynomialTimeControl.lean` passe aux combinaisons finies, avec
  un seul seuil de dimension pour toutes leurs fréquences.

Le résultat est une borne intégrale sur R de |M_phi(t+h)-M_phi(t)| par h C_phi,
avec les queues temporelles constantes de l'interpolant du schéma. Il s'applique
aux mêmes trajectoires qui satisfont déjà les bornes d'entropie, de dissipation
et de translations spatiales. Les constantes ne dépendent ni de N ni de kappa
(0<=kappa<=1), ni de m une fois les fréquences du test incluses.

## Limite précise et étape suivante

L'exhaustion des modes ne prouve pas à elle seule la densité uniforme des
polynômes trigonométriques. Le raccordement à cette densité, puis la compacité
forte L1 des densités avec une sous-suite commune, restent à faire. Aucun de
ces résultats n'est ajouté comme hypothèse analytique. Le contrôle scalaire
utilise le stade auxiliaire lisse; il ne modifie pas les hypothèses Borel du
théorème final et ne constitue pas la construction scalaire originale.
Le théorème complet d'existence faible reste ouvert dans la formalisation.

Mise à jour : la densité et le contrôle pour tous les tests continus périodiques
sont désormais prouvés, voir CONTINUOUS_TEST_TIME_STATUS.md. La compacité forte
des densités reste à démontrer.
