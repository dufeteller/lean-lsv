> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite vérifiée : [marginale autonome et budgets scalaires](AUTONOMOUS_FACTOR_LAW_STATUS.md).

# Covariance et équation faible complètes de la loi périodique

## Stade auxiliaire maintenant raccordé

`exists_periodic_calibrated_law_generator` construit les systèmes finis, leur
limite commune et la loi périodique avec:

- continuité étroite, loi initiale exacte et marginale de prix prescrite à
  CHAQUE instant;
- intégrabilité contre la même occupation des trois entrées de covariance
  et du drift du facteur;
- positivité de la forme quadratique de covariance à chaque point sur [0,T];
- équation faible complète sous forme itérée en temps contre la courbe de lois.

Aucune solution jointe, sous-suite compacte ou intégrabilité des coefficients
contre une loi limite n'est fournie comme hypothèse de cet énoncé d'existence.
Les seules données de loi positives en temps fournies au stade auxiliaire
restent la courbe scalaire indépendante LISSE et ses coefficients auxiliaires.

## Coefficients et flux identifiés

Le terme mixte construit est rho eta sqrt(a V/Mplus). Sa multiplication par
p est égale presque partout au vrai flux mixte déjà identifié par les limites.
Le passage de M à Mplus modifie seulement l'ensemble exceptionnel nul prouvé
précédemment, sans régularisation epsilon ni borne inférieure uniforme.

La variance eta^2 et le drift du facteur b sont raccordés aux deux flux
linéaires existants. Leurs intégrabilités, comme celle du terme mixte, sont
déduites de ces flux et transportées sur le tore. Le drift du prix apparaît
avec le bon coefficient -a V/(2 Mplus) dans le générateur.

La positivité de la covariance est prouvée par décomposition de sa forme
quadratique en carrés et par la borne ORIGINALE sur rho. Elle n'est ni
postulée ni remplacée par la positivité des seules diagonales.

## Générateur et tests

Le générateur contient les quatre termes:

    variance_effective * (phi_xx-phi_x)/2
      + covariance_mixte * phi_xy
      + eta^2 * phi_yy/2 + b * phi_y.

Les dérivées sont celles du relevé en coordonnées PHYSIQUES d'origine. Le
changement vers le tore normalisé transporte les coefficients et ces jets
ensemble; on ne prétend pas que ces coefficients physiques sont directement
ceux des coordonnées normalisées sans facteurs Lx,Ly.

Le test spatial descend continûment sur le tore. L'identité faible issue de
la densité est transportée sur la mesure d'occupation de la même loi, puis
Fubini donne sa forme itérée en temps. L'intégrabilité du terme temporel et
celle du terme générateur sont prouvées AVANT d'utiliser ces deux Fubini.
La convention de Bochner pour les fonctions non intégrables ne sert donc pas
à rendre l'équation vraie artificiellement.

## Portée exacte et travail restant

Ce résultat ferme le raccordement du générateur au stade du TORE FIXÉ LISSE.
Ce n'est toujours pas le théorème principal original sur l'espace entier.
Restent: construction scalaire Borel et scores sous hypothèses originales,
approximations de coefficients et estimations/limites externes compatibles,
plages initiales pour facteurs positifs et singuliers, reconstruction des
processus et Browniennes, interprétation conditionnelle stochastique et vraie
martingale exponentielle. La superposition n'est pas ajoutée comme axiome.

## Vérification

Compilation complète: 3998 tâches réussies. Audit de 1182 racines LSV et
4 racines Brouwer importées, soit 1186 entrées. Seuls propext,
Classical.choice et Quot.sound sont utilisés. Aucun sorry/admit ou axiome
analytique ajouté. Journaux: verification/*full-torus-generator.txt.
Le livre reste inchangé, l'objectif principal reste actif et incomplet.
