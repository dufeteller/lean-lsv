> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

> Suite vérifiée : le flux mixte effectif et sa forme dans le modèle sont
> désormais raccordés. Voir `ACTUAL_MIXED_FLUX_LIMIT_STATUS.md`.
> Le texte ci-dessous conserve le jalon précédent.

# Marginale prescrite et limite du flux calibré effectif

## Étape vérifiée sur le tore auxiliaire lisse

1. L'intégration en facteur de la vraie densité finie est exactement q
   évalué à l'extrémité droite de sa cellule temporelle. Cette identité
   découle du profil marginal du système résolu.
2. L'échantillonnage de q converge vers q dans L1 temps-prix. L'extension
   temporelle nulle est traitée; elle ne crée pas de masse en t=0.
3. La marginale de la densité limite est ainsi identifiée au q prescrit
   presque partout en temps-prix. Cette identité n'est plus une hypothèse
   requise du passage non linéaire.
4. Les intégrales et faits presque partout sont restreints à (0,T] et
   réassociés de (temps,(prix,facteur)) à ((temps,prix),facteur) par de vrais
   lemmes de mesure. Sur cette mesure active, q est strictement positif.
   Aucune positivité fictive de son extension nulle n'est postulée.
5. La variance par cellules est celle des coefficients des solutions finies.
   Son produit avec la densité coïncide avec le numérateur V_i p_i déjà
   identifié fortement. La convergence des deux moments linéaires et la
   conservation de masse satisfont tous les inputs du passage du quotient.
6. `actual_calibrated_flux_L1_tendsto` instancie la convergence forte du
   quotient aux densités et coefficients effectivement construits, pour le
   même objet limite. Il ne suppose pas la convergence du flux.
7. Ce quotient est identifié au flux w_i p_i de chaque système fini, par
   intégration des moments sur sa véritable cellule. La convergence forte
   porte donc sur le flux présent dans les équations d'approximation.
8. `exists_common_actual_calibrated_limit` obtient ensemble une densité
   positive, sa marginale prescrite et cette convergence du flux pour une
   seule sous-suite strictement croissante.

## Ce qui n'est pas encore établi

L'identité marginale est pour l'instant une identité presque partout de la
mesure d'occupation: elle ne prouve pas encore une courbe de lois identifiée
à tous les temps. Le flux calibré ci-dessus ne comprend pas encore tous les
multiplicateurs du générateur ni le flux mixte. Il reste à les raccorder aux
résidus et à l'équation limite, préserver la trace initiale et construire la
courbe. Les limites externes aux hypothèses du livre, les plages de régularité
et la reconstruction probabiliste font toujours partie de l'objectif complet.
Le théorème global n'est pas annoncé démontré. Le livre n'a pas été modifié.
