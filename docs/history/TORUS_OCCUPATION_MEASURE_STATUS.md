> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Suite vérifiée : [coordonnées boréliennes et variance effective](ACTUAL_TORUS_VARIANCE_STATUS.md).

# Égalité des mesures d'occupation et transfert borélien

## Résultat fermé

Pour la MÊME famille finie, la MÊME sous-suite et la MÊME densité p déjà
construites, `torus_occupation_measure_eq` prouve une égalité de mesures sur
le produit temps x tore:

    compactTimeMeasure(T) ⊗ noyau(mu)
      = image de [p(t,z) dt dz] par (t,z) -> (t, torus(z)).

Ici dt est restreint à [0,T] et dz est la mesure de Lebesgue rectangulaire
originelle. Les endpoints temporels n'ont pas de masse de Lebesgue. Aucune
renormalisation de volume spatial n'est introduite. Les deux mesures sont
réellement construites et leur finitude est démontrée.

## Mesurabilité, sans hypothèse supplémentaire sur la courbe

La continuité étroite déjà prouvée ne doit pas être confondue avec la
mesurabilité de toutes les évaluations boréliennes. Ce raccord est maintenant
vérifié:

- Portmanteau rend l'évaluation sur un ouvert semi-continue inférieurement;
- elle est donc mesurable;
- une induction sur les boréliens utilise le complément (masse totale un)
  et les unions dénombrables disjointes;
- la courbe devient ainsi un noyau de Markov effectivement mesurable.

Ce lemme est général: il ne dépend ni des coefficients LSV ni de la densité p.
Il s'applique ici parce que le tore est un espace compact métrisable borélien.

## Unicité sur le produit

Fubini pour le noyau et Fubini pour la densité établissent l'identité des
intégrales des tests f(t)h(z), avec f,h continus bornés. L'identification des
moments d'occupation déjà prouvée suffit pour chaque h. L'unicité des mesures
finies par les tests tensoriels donne alors l'égalité de mesures.

On ne suppose PAS qu'une famille non dénombrable d'identités presque partout
possède spontanément un ensemble exceptionnel commun.

## Tests non bornés

`lawOccupation_integral_transfer` transporte toute fonction BORÉLIENNE réelle
sur temps x tore, sans supposer qu'elle est bornée. Les intégrales de Bochner
ont leurs conventions usuelles en cas de non-intégrabilité.

`lawOccupation_integrable_iff` prouve séparément l'équivalence exacte:

    F intégrable contre l'occupation des lois
      ssi p(t,z) F(t,torus(z)) intégrable contre dt dz.

`timeLaw_integral_transfer` combine cette équivalence avec Fubini et donne
l'intégrale itérée contre mu_t pour tout test borélien dont l'intégrabilité
pondérée est établie. Les futures conditions d'intégrabilité des coefficients
ne sont donc pas ajoutées en hypothèses pour contourner la construction.

## Ce qui reste requis

Il faut encore définir les coefficients et le générateur sur le tore quotient
et vérifier leurs identités avec les flux rectangulaires déjà identifiés. La
superposition et les processus stochastiques ne sont PAS encore construits.

La portée reste le stade auxiliaire du TORE FIXÉ LISSE avec courbe scalaire
indépendante fournie. La construction scalaire Borel, toutes les limites
externes/estimations uniformes du grand théorème, les applications positives
et singulières aux plages initiales, les Browniennes et la vraie martingale
restent à fermer. Aucun théorème d'existence sous hypothèses originales n'est
revendiqué comme achevé.

## Vérification

Compilation complète: 3989 tâches réussies. Audit: 1136 racines LSV plus
4 racines Brouwer importées, soit 1140 entrées. Seuls propext,
Classical.choice et Quot.sound sont utilisés. Aucun sorry/admit ni axiome
analytique ajouté. Journaux: verification/*torus-occupation-measure.txt.
Le livre est inchangé; l'objectif principal reste actif et incomplet.
