> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

Jalon suivant : [raccord de Fréchet et lissage C2](FRECHET_TEST_SMOOTHING_STATUS.md).

# Extension des tests : stabilité vérifiée, approximation C2 encore ouverte

## Fermeture de la véritable identité faible

`actual_weak_identity_test_closure` porte sur la même densité `StrongDensityLimit`
et les quatre flux conditionnels déjà identifiés. Si une suite de tests lisses
satisfait leurs identités faibles et approche uniformément :

- le test lui-même sur le rectangle ;
- les quatre poids spatiaux effectifs du générateur
  `(phi_xx-phi_x)/2`, `phi_xy`, `phi_yy/2`, `phi_y`,

avec une erreur epsilon_n qui tend vers zéro, alors le test limite satisfait la
véritable identité faible, y compris son terme initial. Toutes les intégrabilités
sont déduites : seule l'intégrabilité des champs limites est utilisée ; aucune
borne ponctuelle de la densité ou des flux n'est demandée.

`uniform_weighted_tests_L1` et `uniform_weighted_tests_integral` donnent le
contrôle analytique général contre un champ intégrable signé, sur une mesure
quelconque. Les bornes des tests temporels et spatiaux nécessaires à
l'instantiation LSV sont obtenues sur les cylindres compacts.

## Construction de l'approximation : avancée et obligation restante

`hasDerivAt_rectIntegral_parameter` démontre la règle de Leibniz sur le vrai
rectangle pour un paramètre réel. L'intégrande et sa dérivée paramétrique sont
continus ; aucune dérivabilité selon les variables intégrées n'est nécessaire.

`coordinateX_periodicSpatialConvolution` et
`coordinateY_periodicSpatialConvolution` placent les dérivées de coordonnées
sur le test lisse, même avec un noyau seulement continu et périodique.
Ces preuves utilisent la substitution périodique et la règle de Leibniz ;
elles ne supposent pas une formule de dérivée de convolution.

ATTENTION : `partialX` et `partialY` dans le générateur sont définis par
`fderiv`. Les nouveaux résultats de convolution portent encore sur les
`deriv` des sections de coordonnées. Le raccord à la différentiabilité de
Fréchet totale reste à prouver. Il ne doit pas être considéré comme acquis
par la seule existence des dérivées partielles.

Il reste ensuite à construire une suite effective de polynômes de Fourier
avec convergence uniforme des tests ET de leurs poids du générateur. La
densité C0 déjà prouvée ne suffit pas. Le lemme de fermeture est donc une
étape, pas une preuve cachant cette construction dans une hypothèse sur les
coefficients LSV. L'existence périodique complète, la courbe de lois continue,
les limites externes et la reconstruction stochastique restent ouvertes.

Aucune hypothèse ni plage de régularité du théorème du livre n'a été modifiée.
