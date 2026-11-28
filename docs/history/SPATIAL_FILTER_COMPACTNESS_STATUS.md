> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

> Mise à jour : le retrait du lissage est désormais démontré. Voir
> `ACTUAL_DENSITY_STRONG_TIME_STATUS.md`. Le document ci-dessous décrit
> le jalon précédent, conservé comme historique.

# Contrôle fort après convolution spatiale : vérifié

L'étape suivante de la compacité est maintenant formalisée : les translations
TEMPORELLES des densités après toute convolution spatiale continue périodique
fixée sont petites dans la vraie norme L1 de l'espace-temps. Les densités
proviennent de la même famille finie, prolongée par zéro en temps.

## Construction et estimations dérivées

- `FiniteRankDensityTime.lean` construit les reconstructions de rang fini à
  partir des vrais moments de p_bar, puis prouve leur contrôle temporel L1
  par Fubini et les estimations des moments. Les intégrabilités sont démontrées.
- `FourierSpatialFilter.lean` développe la phase de z-u et les identités
  sin/cos. La convolution par un polynôme de Fourier est EXACTEMENT une telle
  reconstruction de rang fini, avec les coefficients réels et imaginaires
  corrects. `FourierFilterTimeControl.lean` instancie le contrôle temporel pour
  ces convolutions effectives.
- `PeriodicConvolutionApproximation.lean` prouve qu'une erreur uniforme delta
  entre deux noyaux donne une erreur ponctuelle delta contre toute densité
  de masse unitaire, et une erreur spatiale Lx Ly delta. L'approximation
  Fourier des noyaux est construite, et non postulée. Les intégrales utilisent
  toujours les mesures de Lebesgue non normalisées.
- `GridDensitySliceOperators.lean` dérive la mesurabilité, l'intégrabilité
  en mesure produit et l'intégrale L1 des images spatiales des cellules.
  `GridConvolutionKernelError.lean` en déduit l'erreur uniforme espace-temps
  T Lx Ly delta, indépendamment de la dimension, de la grille, de la
  pénalisation et des maxima des densités.
- `SpaceTimeTranslationTransfer.lean` prouve l'invariance L1 sous translation
  de la seule variable temporelle, puis l'estimation de transfert : erreur
  temporelle de P <= erreur temporelle de Q + 2 ||P-Q||_L1. Aucune invariance
  spatiale de la mesure rectangulaire n'est supposée.
- `ContinuousKernelTimeControl.lean` combine ces résultats pour TOUT noyau
  continu périodique fixé, avec un véritable module de petite translation
  uniforme sur la famille de budget H4 donné.
- `UniformConvolutionFiniteRank.lean` expose l'approximation uniforme de cette
  famille convoluée par un vrai opérateur de rang fini des mêmes moments.
- `TorusWrappedTranslations.lean` ramène les translations à leurs vrais
  représentants courts. Le contrôle spatial de p_bar utilise donc la norme
  dans AddCircle Lx et AddCircle Ly, y compris près des côtés opposés du
  rectangle. Cette réduction est prouvée par périodicité, et non ajoutée
  comme une estimation indépendante.

## Limite précise

Il ne s'agit PAS encore d'un contrôle temporel L1 des densités non convoluées.
Le noyau est fixé. Il faut construire des noyaux périodiques positifs de masse
un formant une approximation de l'identité, déduire leur erreur uniforme sur
p_bar à partir du contrôle spatial déjà prouvé, puis fermer la compacité forte
et extraire une sous-suite commune. Cette convergence de lissage n'a pas été
introduite comme prémisse du théorème principal ci-dessus.

Le stade demeure lisse, auxiliaire et sur un tore fixé. Le budget H4 utilisé
est celui déjà démontré pour la famille construite. Aucune hypothèse du livre
n'est renforcée; les limites originales et la reconstruction stochastique
restent à formaliser. Le livre n'a pas été modifié. Le théorème complet
n'est pas annoncé comme achevé.
