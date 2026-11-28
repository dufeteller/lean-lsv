> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

> Suite : voir `ACTUAL_VARIANCE_MOMENTS_STATUS.md` pour la convergence
> du produit de variance et des deux moments linéaires de cette même limite.

# Compacité forte des densités finies : vérifiée sur le tore auxiliaire

## Portée exacte

Les données sont `SmoothPeriodicScalarCurve` et son profil factoriel lisse,
avec la famille finie déjà construite. Le résultat ne suppose ni une solution
jointe limite ni une propriété de compacité des densités.
Il ne remplace pas les hypothèses Borel et les classes du théorème général
par des hypothèses lisses: ce stade reste une étape de l'approximation.

## Démonstration formalisée

1. La compacité de combinaisons de vecteurs fixes à coefficients bornés
   suit de la compacité des boîtes de dimension finie et de la continuité.
   L'approximation uniforme par des ensembles compacts donne la précompacité
   métrique; la complétude donne ensuite une sous-suite fortement convergente.
2. Pour des chemins à nombre fini de sauts, la variation totale et la valeur
   initiale bornées donnent une précompacité forte dans L1 sur l'intervalle.
   Les centres temporels sont construits; l'erreur et les coefficients
   regroupés sont bornés sans dépendre du nombre de sauts initial.
3. Les moments de Fourier des trajectoires LSV possèdent précisément ces
   bornes. Les modes de fréquence factorielle non nulle utilisent leurs vraies
   équations finies; les modes scalaires utilisent la marginale prescrite.
   Les premiers termes, avant inclusion du mode dans l'espace de Fourier,
   forment un ensemble fini et ne compromettent pas la précompacité.
4. Le prolongement temporel par zéro est une isométrie L1. Le raccordement
   aux véritables moments de pbar tient compte du point t=0, négligeable.
5. Le produit d'un coefficient temporel L1 avec un profil spatial intégrable
   est un opérateur uniformément continu, avec distance multipliée par
   l'intégrale de la valeur absolue du profil. Ainsi les reconstructions
   spatiales de rang fini de la même famille sont réellement précompactes.
6. Les densités non lissées sont uniformément approchées par ces
   reconstructions. `density_L1_totallyBounded` prouve leur précompacité dans
   le vrai L1 espace-temps, puis `density_strong_subsequence` extrait une
   unique sous-suite strictement croissante qui converge fortement.
7. Une extraction supplémentaire conserve cette convergence et donne la
   convergence presque partout des représentants des densités originales.
   Le même objet limite est positif, nul hors de (0,T] en temps et son
   intégrale espace-temps vaut T. La sous-suite n'est pas supposée dans les données.

## Noms principaux

- `LSV.SmoothPeriodicScalarCurve.exists_actual_density_strong_subsequence`
- `LSV.SelectedFiniteDensitySequence.density_L1_totallyBounded`
- `LSV.SelectedFiniteDensitySequence.density_positive_strong_ae_subsequence`

## Travail restant dans l'objectif complet

La compacité obtenue n'affirme pas encore que la limite résout l'équation
non linéaire. Il reste à raccorder les flux, les résidus, les estimations
et la marginale au même objet, puis construire sa courbe de lois et préserver
la trace initiale. Les limites externes, les classes originales (dont facteurs
positifs et variance singulière) aux exposants inchangés et la reconstruction
stochastique demeurent à formaliser. Le théorème complet reste non démontré.
Le livre n'a pas été modifié.
