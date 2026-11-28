> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite vérifiée : [égalité des mesures d’occupation](TORUS_OCCUPATION_MEASURE_STATUS.md).

# Courbe de probabilités sur le tore et calibration à chaque instant

## Résultat fermé au stade auxiliaire périodique lisse

`SmoothPeriodicScalarCurve.exists_periodic_probability_curve` construit
simultanément la densité d'occupation p et une courbe mu de vraies mesures de
probabilité sur le tore compact normalisé. L'énoncé prend uniquement les
données scalaires auxiliaires et leurs profils de coefficients lisses; aucune
solution jointe, courbe limite, identification de flux ou sous-suite compacte
n'est supposée en entrée.

La courbe est étroitement continue. En zéro, elle est exactement l'image de
la densité jointe initiale avec la mesure de Lebesgue RECTANGULAIRE ORIGINALE.
Sa première marginale est, à CHAQUE instant de [0,T], l'image de q(t,x)dx sur
le cercle du prix. La même densité p satisfait l'équation non linéaire faible
pour tous les tests spatiaux lisses périodiques et les tests temporels déjà
précisés dans l'énoncé. Tous les flux sont ceux du même objet construit.

## Chaîne de justifications

1. Les fonctions continues sur le tore ont des relevés continus de périodes
   Lx,Ly. Le changement de coordonnées ne remplace pas les intégrales de
   Lebesgue du schéma par une mesure de Haar normalisée.
2. À chaque instant, les moments continus déjà construits définissent une
   fonctionnelle linéaire positive sur les fonctions continues à support
   compact du tore. Sa valeur sur la constante un vaut un.
3. La représentation de Riesz--Markov--Kakutani de Mathlib, vérifiée par le
   noyau, fournit la mesure. La valeur de l'intégrale de un prouve que c'est
   une probabilité. Ce théorème n'est pas ajouté comme axiome analytique.
4. La continuité de toutes les intégrales contre les fonctions continues
   bornées implique la continuité étroite de la courbe.
5. Chaque test continu de la courbe est égal, presque partout en temps, à
   son intégrale contre la MÊME densité d'occupation. Cette identification
   est actuellement formulée TEST PAR TEST; une égalité typée des mesures
   d'occupation sur le produit temps-tore reste à raccorder.
6. La loi initiale est définie explicitement par withDensity puis image
   mesurable. L'unicité des mesures finies par leurs tests continus prouve
   son égalité avec mu(0), pas seulement une identité d'occupation.
7. Fubini transporte la marginale scalaire d'occupation en identité de
   moments presque partout. Les deux représentants sont continus sur [0,T];
   leur égalité est donc vraie à CHAQUE instant, y compris aux bords.
8. Une seconde construction withDensity pour q(t,x)dx et l'unicité des mesures
   finies donnent la calibration comme égalité de mesures de probabilité.

Le prolongement constant hors [0,T] sert uniquement à donner une fonction
mu : R -> ProbabilityMeasure, commode pour les intégrales en temps. Il ne
modifie aucune loi sur l'intervalle du problème.

## Limites exactes et prochaines étapes

Il s'agit du TORE FIXÉ avec une courbe scalaire LISSE indépendante fournie.
La construction scalaire originale sous coefficients Borel, les estimations
et limites externes sur tores croissants, les profils positifs et singuliers
aux plages d'exposants du livre restent requis. La superposition, la
construction des processus/Browniennes, l'identification conditionnelle
stochastique et la vraie martingale exponentielle restent également ouverts.

Il reste aussi à transformer l'identification faible test par test de
l'occupation en une égalité de mesures sur temps-tore et à transporter les
flux/générateur au même espace quotient pour les prochaines étapes. La
courbe et sa marginale ne suffisent pas à revendiquer la superposition.

## Vérification

Compilation complète: 3966 tâches réussies. Audit de 1122 racines LSV et
4 racines Brouwer importées, soit 1126 entrées. Seuls propext,
Classical.choice et Quot.sound sont utilisés; aucun sorry/admit ni axiome
analytique ajouté. Journaux: verification/*torus-probability-curve.txt.
Les sources du livre restent inchangées et le théorème principal complet
reste explicitement non terminé.
