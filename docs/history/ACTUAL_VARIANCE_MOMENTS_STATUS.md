> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

> Suite vérifiée : la marginale prescrite et le flux calibré effectif sont
> désormais raccordés. Voir `ACTUAL_CALIBRATED_FLUX_LIMIT_STATUS.md`.
> Le texte ci-dessous conserve le jalon précédent.

# Produits de variance et moments linéaires de la même limite forte

## Résultats vérifiés au stade lisse sur tore fixé

- Les coefficients sont échantillonnés aux véritables extrémités droites
  des cellules utilisées pour la densité finie. Leur erreur de produit avec
  la densité est intégrable et tend vers zéro en L1 espace-temps, par continuité
  uniforme sur le cylindre compact. Aucun maximum de la densité n'intervient.
- Les produits d'une densité et d'un coefficient continu sur ce cylindre
  convergent fortement lorsque la densité converge fortement et conserve son
  support temporel. La borne du coefficient est dérivée, non postulée.
- L'intégrabilité de l'erreur et des produits échantillonnés est aussi prouvée
  pour les grilles grossières: seules leurs petites erreurs sont asymptotiques.
- Pour la variance, l'identité entre le produit échantillonné et V_i p_i des
  véritables systèmes finis découle de `candidate_eq` et de la définition des
  coefficients. Ainsi la convergence forte de V_n p_n vers V p n'est pas une
  hypothèse supplémentaire.
- `exists_common_density_variance_limit` conserve la même sous-suite forte,
  la même densité positive et son support, et prouve son produit de variance.
- L'intégration en facteur est une contraction L1. La réassociation entre
  (temps,(prix,facteur)) et ((temps,prix),facteur) et ses mesures est justifiée.
  Les deux moments linéaires intégrale_y p_n et intégrale_y V_n p_n convergent
  fortement vers ceux de cette même limite.

## Limites précises et suite du travail

Ces deux moments ne suffisent pas encore à annoncer le passage du quotient
calibré. Il reste à identifier la première marginale limite au q scalaire
prescrit (avec le temps discrétisé), puis appliquer les théorèmes de convergence
non linéaire au même objet et gérer les ensembles où la marginale est nulle.
Le passage des résidus vers l'équation, la courbe de lois, les limites externes
aux hypothèses originales et la reconstruction stochastique restent à achever.
Le théorème complet n'est pas annoncé démontré. Le livre n'a pas été modifié.
