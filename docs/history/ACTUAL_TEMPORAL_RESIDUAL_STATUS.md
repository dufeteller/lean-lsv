> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Jalon suivant : [identité faible, tous les modes](ACTUAL_WEAK_FOURIER_STATUS.md).

# Équation temporelle des systèmes résolus : jalon vérifié

## Ce qui est démontré

Les nouveaux modules ne supposent aucune équation faible limite.

- `DiscreteTimeIntegrationByParts` démontre la sommation télescopique sur
  `Fin (N+1)`, la sommation par parties et le calcul intégral exact du test
  dérivé contre l'interpolant implicite. Les cellules sont les vrais intervalles
  semi-ouverts `(i*tau,(i+1)*tau]`, avec extension par zéro. Le terme initial
  provient du télescopage, pas d'une hypothèse sur la trace limite.
- `FiniteTrajectoryTimeEquation.time_equation_on_span` remplace les sauts par
  les équations de chaque système effectivement résolu. Le terme terminal
  reste explicite. La valeur du test pondérant un saut est celle du bord gauche.
- `ActualTemporalPenaltyLimit` applique le budget H4 de la famille sélectionnée
  à son vrai paramètre diagonal. La pénalisation tend vers zéro, même pondérée
  par les valeurs d'un test temporel continu. La borne du test sur `[0,T]` est
  dérivée par compacité ; aucun résidu évanescent n'est fourni comme donnée.
- `TemporalCellQuadrature` démontre l'intégrabilité des produits sur les cellules,
  leur intégrale exacte et la borne d'erreur de quadrature à gauche. La borne
  porte sur un test temporel Lipschitz ; aucune régularité temporelle de la
  densité ou des flux n'est ajoutée.
- `ActualTemporalResidualLimit` applique cette erreur au vrai générateur des
  trajectoires sélectionnées, avec sa borne uniforme déjà déduite du modèle.
  Le résidu temporel, comprenant la densité initiale, tend vers zéro pour tout
  test spatial éventuellement contenu dans les espaces de Fourier résolus.
  Pour les modes réels à fréquence factorielle non nulle, cette appartenance
  est déduite du théorème d'exhaustion, donc n'est plus une prémisse abstraite.

Les tests temporels satisfont ici : beta Lipschitz sur R, beta' continue,
HasDerivAt beta (beta'(t)) t et beta(T)=0. Ces conditions concernent les TESTS,
non les coefficients Borel du théorème final. Les tests lisses à support compact
font partie de la classe visée ; leur instantiation systématique reste à faire.

## Ce que ce jalon ne prouve pas

Le résidu contient encore des intégrales scalaires du schéma. Il faut identifier
leur limite avec les intégrales contre la même densité forte et le même noyau
limite déjà construits, par Fubini, restriction temporelle et identification des
moments. Il faut ensuite raccorder les modes scalaires à l'équation indépendante
pour q, puis étendre aux tests spatiaux lisses périodiques dans une topologie
contrôlant les deux dérivées du générateur. La densité C0 de Fourier déjà prouvée
ne suffit pas à cette dernière extension.

La courbe de lois continue et sa trace au temps zéro restent à construire.
Le passage à l'espace entier, les hypothèses originales et leurs budgets de
moments/exposants, ainsi que la reconstruction stochastique restent requis.
Le théorème complet d'existence faible n'est pas démontré par ce jalon.

Aucune hypothèse ni plage de régularité du livre n'a été modifiée.
