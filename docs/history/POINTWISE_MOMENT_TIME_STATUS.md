> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite vérifiée : [moments limites continus](CONTINUOUS_DENSITY_MOMENTS_STATUS.md).

# Contrôle temporel ponctuel des moments et état commun à chaque instant

## Contrôle plus fort que les anciennes translations intégrées

Le comptage exact des seuils de la grille donne : le nombre de sauts entre u et v,
fois tau, est au plus v-u+tau. Le défaut d'une cellule est conservé explicitement,
y compris près de zéro et des deux extrémités de la grille.

`finiteJumpPath_pointwise_modulus` en déduit un contrôle ponctuel de la vraie
interpolation à sauts à partir de ses incréments. Ce résultat n'affirme pas que
chaque interpolation discontinue est continue.

Pour les moments de chaque système résolu :

- les tests de l'espace de Fourier utilisent les incréments effectivement
  démontrés et leur vraie pénalisation H4 ;
- les tests scalaires utilisent la fermeture exacte de la marginale et n'ont
  AUCUNE pénalisation dans leur équation ;
- le moment en zéro est exactement celui de la densité initiale.

Pour la MÊME famille sélectionnée, chaque mode réel admet une constante C et
une suite e_n >= 0, e_n -> 0, tels que, pour tout n assez grand et tous u <= v,

    |moment_n(v)-moment_n(u)| <= C*(v-u) + e_n.

Le défaut est construit à partir de C*tau_n et de la vraie variation totale
H4 dont la convergence vers zéro est déjà prouvée. Pour les modes scalaires,
la borne par ce défaut est seulement une majoration ; aucun terme H4 n'est
inventé dans leur équation.

## Tous les tests continus périodiques

Les combinaisons finies conservent un défaut commun tendant vers zéro, par un
calcul effectif sur leurs coefficients. La densité C0 de Fourier et la stabilité
uniforme du couplage contre une densité de masse un donnent alors : pour chaque
test continu périodique phi et chaque epsilon>0, il existe delta>0 et N tels que
pour n>=N et TOUS u,v réels avec |v-u|<=delta,

    |moment_n(v)-moment_n(u)| <= epsilon.

Il s'agit d'équicontinuité ASYMPTOTIQUE ponctuelle. On ne suppose ni la continuité
des chemins à sauts, ni une équicontinuité de tous les premiers termes de la suite.
Le même raisonnement donne le contrôle uniforme des moments près de l'instant
initial. Ces conclusions sont obtenues pour les systèmes déjà construits.

## Un seul état spatial à chaque instant, indépendant du test

`finiteJumpPath_common_endpoint` choisit l'indice de grille à partir du TEMPS
uniquement, avant toute valeur ou tout test. `momentStateDensity` utilise cet
indice dans la vraie trajectoire. Pour chaque instant réel, cette densité est
lisse, strictement positive et de masse de Lebesgue un. Ses couplages coïncident
avec TOUS les moments interpolés. Le choix d'état ne dépend donc pas du test.

Cette assertion est formulée avec de vraies densités. La construction typée
des mesures de probabilité sur le tore compact et celle de leur courbe limite
restent à raccorder.

## Ce qui reste ouvert

On n'a pas encore construit la courbe de probabilités limite étroitement
continue. Il reste à construire les moments limites continus, à les identifier
aux sections de la densité d'occupation, puis à les représenter par les mesures
et à préserver la trace initiale et la marginale à CHAQUE instant. Le contrôle
ponctuel ci-dessus prépare ce passage mais ne le remplace pas.

Le cadre est toujours le tore auxiliaire lisse. Les hypothèses originales,
les limites externes et toutes les conclusions stochastiques du théorème
principal restent requises, avec les mêmes hypothèses et plages d'exposants.
