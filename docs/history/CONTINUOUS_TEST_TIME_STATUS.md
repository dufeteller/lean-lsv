> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Densité des tests et contrôle temporel continu : vérifiés

Les tests sin/cos effectifs du schéma sont maintenant raccordés à la densité
uniforme de Fourier sur le tore rectangulaire. Cette propriété n'est plus une
prémisse analytique. Le raccordement utilise le théorème Stone--Weierstrass de
Mathlib et les définitions effectives des caractères multivariés.

## Résultats construits

1. `FourierTestDensity.lean` identifie les caractères multivariés normalisés
   aux exponentielles de la phase du schéma. Leurs parties réelles et imaginaires
   sont exactement ses cosinus et sinus. Les combinaisons complexes finies
   donnent l'approximation uniforme par polynômes réels, avec leurs vrais
   coefficients. Aucune intégrale de Haar n'est substituée aux intégrales
   de Lebesgue non normalisées du schéma.
2. `FiniteMomentUniformApproximation.lean` prouve que l'interpolant de sauts
   prend toujours une valeur d'extrémité de la trajectoire, y compris sur ses
   deux queues temporelles. La masse unitaire donne une erreur de moment au
   plus delta pour une erreur uniforme de test delta, sans facteur de volume.
3. `ContinuousTestTimeTransfer.lean` transfère le contrôle temporel d'un
   polynôme à son test approché sur [0,T], avec erreur explicite 2 delta T.
4. `ContinuousTorusMomentControl.lean` déduit pour tout test réel continu sur
   le tore une borne epsilon+h C, constante choisie avant la grille, la
   pénalisation et la trajectoire, pour tous les rangs de Fourier assez grands.
5. `PeriodicTestDescent.lean` construit le passage d'une fonction continue
   périodique sur R² au tore via les deux quotients. La continuité JOINTE est
   prouvée par le produit des applications quotient ouvertes. L'approximation
   et le contrôle temporel sont donc disponibles pour les tests originaux du
   rectangle. Un véritable module de petite translation est déduit : pour
   chaque epsilon>0 il existe delta>0 et un seuil de Fourier, puis toutes les
   grilles et trajectoires de budget H4 fixé satisfont la borne epsilon pour
   0<=h<=delta.

Ces résultats s'appliquent au stade auxiliaire lisse sur un tore fixé, aux
mêmes trajectoires déjà construites avec les bornes d'entropie, de gradients
et de translations spatiales. Le budget H4 explicite est celui déjà démontré
pour cette famille, pas une hypothèse ajoutée à la solution finale.

## Ce qui reste à prouver

Le contrôle porte sur l'intégrale temporelle de la valeur absolue des MOMENTS
contre chaque test fixé. Il n'est pas une borne des translations de la densité
dans L1 de l'espace-temps. Il reste à déduire cette compacité forte avec une
sous-suite commune, puis à identifier la limite non linéaire. La construction
scalaire sous les coefficients Borel d'origine, les limites externes, les
applications positives/singulières et la reconstruction stochastique restent
également à raccorder. Le théorème complet d'existence faible n'est pas annoncé
comme achevé. Le livre n'a pas été modifié.
