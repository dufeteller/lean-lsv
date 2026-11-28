> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

> Suite vérifiée : les trois autres flux et le générateur testé complet
> sont raccordés. Voir `ACTUAL_GENERATOR_LIMIT_STATUS.md`.
> Le texte ci-dessous conserve le jalon précédent.

# Flux mixte effectif : convergence forte sur la même sous-suite

## Portée

Étape auxiliaire lisse sur le tore fixé, à partir de la même suite de systèmes
finis résolus et de la densité limite déjà obtenue. Le théorème général du
livre sous ses hypothèses initiales reste l'objectif, non un résultat acquis.

## Résultats nouvellement vérifiés

- L'intégrabilité et la positivité des flux calibrés, approximants et limite,
  sont dérivées des moments effectivement identifiés et de leur marginale.
- Le produit sqrt(flux calibré) sqrt(densité) converge fortement dans L1;
  il est identifié au terme sqrt(w_i) p_i des véritables cellules finies.
- Pour tout coefficient continu du cylindre auxiliaire, ses véritables
  échantillons temporels sont mesurables, uniformément bornés et convergent
  presque partout. Les bornes et la convergence ne sont pas postulées.
- Le coefficient de prix est traité séparément, car il est moyenné en temps
  dans la construction. La consistance de cette moyenne et l'échantillonnage
  continu fournissent sa borne et sa convergence; sa racine suit par continuité.
- Les multiplicateurs rho eta et sqrt(a moyen) donnent la convergence forte
  du flux mixte complet. L'expression reconstruite est exactement C0 des
  équations finies, cellule par cellule.
- `finite_mixed_flux_L1_tendsto` porte donc sur le véritable flux mixte des
  approximations, avec la même sous-suite et le même objet limite que le
  flux calibré et la densité, sans extraction indépendante.
- `exists_common_actual_mixed_limit` construit ensemble cette densité,
  sa positivité, son support temporel, sa marginale prescrite et le flux mixte.
- La positivité du véritable dénominateur conditionnel limite est démontrée
  presque partout. Le produit de racines limite est identifié à l'expression
  rho eta sqrt(a V/M) p du modèle, y compris sur l'ensemble où p=0; aucune
  borne inférieure uniforme de p ou M n'a été introduite.

## Restant pour l'objectif complet

Il faut encore raccorder les autres flux pondérés du générateur, les résidus
finis, l'équation faible et sa trace initiale à la même limite. La courbe de
lois à tous les temps, les limites externes pour les coefficients initiaux et
les classes du livre aux exposants inchangés, puis la reconstruction
stochastique restent à formaliser. La convergence d'un flux seul n'est pas
présentée comme une preuve de l'équation limite. Le livre n'a pas été modifié.
