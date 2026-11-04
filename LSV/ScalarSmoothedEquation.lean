import LSV.ScalarClassicalMoments

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

def circleCoefficient (d : SmoothPeriodicScalarInput) (t : ℝ) : C(UnitAddCircle,ℝ) :=
  ⟨fun z => scalarCircleField d.L d.a d.periodic_a (t,z),
    (scalarCircleField_continuous d.L d.a d.smooth_a.continuous d.periodic_a).comp
      (continuous_const.prodMk continuous_id)⟩

theorem circleCoefficient_rep (d : SmoothPeriodicScalarInput) (t : ℝ) (z : UnitAddCircle) :
    d.circleCoefficient t z=d.a (t,d.L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)) :=
  scalarCircleField_rep d.L d.a d.periodic_a (t,z)

/-- Regularization of the one already selected law, at every time. -/
def smoothedDensity (d : SmoothPeriodicScalarInput) (K : ScalarPeriodicKernel d.L)
    (t x : ℝ) : ℝ := K.average (d.weakLaw t) x

/-- The forward flux must be smoothed before differentiating. It is in
general different from a(t,x) times the smoothed density. -/
def smoothedFlux (d : SmoothPeriodicScalarInput) (K : ScalarPeriodicKernel d.L)
    (t x : ℝ) : ℝ := K.weightedAverage (d.weakLaw t) (d.circleCoefficient t) x

theorem smoothedDensity_joint_continuous (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) : Continuous (fun tx : ℝ × ℝ => d.smoothedDensity K tx.1 tx.2) := by
  have hK : Continuous K.circleTest :=
    ContinuousMap.continuous_of_continuous_uncurry K.circleTest K.circleTest_joint_continuous
  exact continuous_circle_probability_pairing (fun tx : ℝ × ℝ => d.weakLaw tx.1)
    (d.weakLaw_continuous.comp continuous_fst) (fun tx => K.circleTest tx.2) (hK.comp continuous_snd)

theorem smoothedFlux_joint_continuous (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) : Continuous (fun tx : ℝ × ℝ => d.smoothedFlux K tx.1 tx.2) := by
  have hK : Continuous K.circleTest :=
    ContinuousMap.continuous_of_continuous_uncurry K.circleTest K.circleTest_joint_continuous
  have ha : Continuous d.circleCoefficient := ContinuousMap.continuous_of_continuous_uncurry
    d.circleCoefficient (scalarCircleField_continuous d.L d.a d.smooth_a.continuous d.periodic_a)
  exact continuous_circle_probability_pairing (fun tx : ℝ × ℝ => d.weakLaw tx.1)
    (d.weakLaw_continuous.comp continuous_fst)
    (fun tx => d.circleCoefficient tx.1*K.circleTest tx.2)
    ((ha.comp continuous_fst).mul (hK.comp continuous_snd))

theorem smoothedDensity_smooth_space (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) : ContDiff ℝ ∞ (d.smoothedDensity K t) :=
  K.average_smooth d.hL (d.weakLaw t)

theorem smoothedFlux_smooth_space (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) : ContDiff ℝ ∞ (d.smoothedFlux K t) :=
  K.weightedAverage_smooth d.hL (d.weakLaw t) (d.circleCoefficient t)

theorem smoothedFlux_deriv (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) :
    deriv (d.smoothedFlux K t)=d.smoothedFlux K.derivative t :=
  funext (fun x => (K.weightedAverage_hasDerivAt d.hL (d.weakLaw t) (d.circleCoefficient t) x).deriv)

theorem smoothedGenerator_identity (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t x : ℝ) :
    d.weakGeneratorMoment (K.circleTest x) t=
      (d.smoothedFlux K.derivative.derivative t x+d.smoothedFlux K.derivative t x)/2 := by
  have he : (fun y : ℝ => K.circleTest x ((y/d.L : ℝ) : UnitAddCircle))=K.reflected x :=
    funext (K.circleTest_coe d.hL x)
  have hi (J : ScalarPeriodicKernel d.L) : Integrable
      (fun z => d.circleCoefficient t z*J.circleTest x z) (d.weakLaw t : Measure UnitAddCircle) :=
    ((d.circleCoefficient t).continuous.mul (J.circleTest x).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold weakGeneratorMoment
  rw [he]
  simp only [generator]
  rw [K.reflected_deriv_two,K.reflected_deriv]
  simp only [sub_neg_eq_add]
  change _=((∫ z, d.circleCoefficient t z*K.derivative.derivative.circleTest x z ∂(d.weakLaw t : Measure UnitAddCircle))+
    (∫ z, d.circleCoefficient t z*K.derivative.circleTest x z ∂(d.weakLaw t : Measure UnitAddCircle)))/2
  rw [← integral_add (hi K.derivative.derivative) (hi K.derivative),← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    dsimp only
    rw [d.circleCoefficient_rep,K.derivative.derivative.circleTest_rep,K.derivative.circleTest_rep]
    ring)

/-- Exact classical equation of the spatially smoothed law, without any
regularity or positivity assumption on the unsmoothed density. -/
theorem smoothedDensity_hasDerivAt_time (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) (ht : t∈Ioo 0 d.T) (x : ℝ) :
    HasDerivAt (fun s => d.smoothedDensity K s x)
      ((deriv (deriv (d.smoothedFlux K t)) x+deriv (d.smoothedFlux K t) x)/2) t := by
  have hd := d.weakMoment_hasDerivAt (K.circleTest x) (K.circleTest_smooth d.hL x) t ht
  rw [d.smoothedGenerator_identity] at hd
  rw [d.smoothedFlux_deriv,d.smoothedFlux_deriv]
  exact hd

theorem smoothedDensity_initial_evolution (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) (ht : t∈Icc 0 d.T) (x : ℝ) :
    d.smoothedDensity K t x=(∫ y in Icc 0 d.L, d.r y*K.value (x-y))+
      ∫ s in 0..t, (d.smoothedFlux K.derivative.derivative s x+d.smoothedFlux K.derivative s x)/2 := by
  have he := d.weakMoment_initial_evolution (K.circleTest x) (K.circleTest_smooth d.hL x) t ht
  simp_rw [K.circleTest_coe d.hL,d.smoothedGenerator_identity] at he
  exact he

/-- Testwise occupation identification; no common exceptional set for an
uncountable family of x is claimed here. -/
theorem smoothedDensity_occupation (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (x : ℝ) :
    (fun t => d.smoothedDensity K t x) =ᵐ[compactTimeMeasure d.T]
      (fun t => ∫ y in Icc 0 d.L, d.weakDensity (t,y)*K.value (x-y)) := by
  have he := d.weakLaw_occupation_moments (K.circleTest x)
  simp_rw [K.circleTest_coe d.hL] at he
  exact he

def smoothingCommutator (d : SmoothPeriodicScalarInput) (K : ScalarPeriodicKernel d.L)
    (t x : ℝ) : ℝ := d.smoothedFlux K t x-d.a (t,x)*d.smoothedDensity K t x

theorem smoothingCommutator_integral (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t x : ℝ) :
    d.smoothingCommutator K t x=
      ∫ z, (d.circleCoefficient t z-d.a (t,x))*K.circleTest x z ∂(d.weakLaw t : Measure UnitAddCircle) := by
  have hi : Integrable (fun z => d.circleCoefficient t z*K.circleTest x z)
      (d.weakLaw t : Measure UnitAddCircle) :=
    ((d.circleCoefficient t).continuous.mul (K.circleTest x).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun z => d.a (t,x)*K.circleTest x z) (d.weakLaw t : Measure UnitAddCircle) :=
    ((K.circleTest x).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul (d.a (t,x))
  unfold smoothingCommutator smoothedFlux smoothedDensity ScalarPeriodicKernel.weightedAverage ScalarPeriodicKernel.average
  rw [← integral_const_mul,← integral_sub hi hj]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by ring)

theorem smoothedFlux_decomposition (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) :
    d.smoothedFlux K t=(fun x => d.a (t,x)*d.smoothedDensity K t x+d.smoothingCommutator K t x) := by
  funext x
  simp [smoothingCommutator]

/-- The coefficient commutator is kept inside the spatial derivatives.
No claim that its derivatives converge follows from an L1 bound on it. -/
theorem smoothedDensity_corrected_equation (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) (ht : t∈Ioo 0 d.T) (x : ℝ) :
    let F := fun y => d.a (t,y)*d.smoothedDensity K t y+d.smoothingCommutator K t y
    HasDerivAt (fun s => d.smoothedDensity K s x)
      ((deriv (deriv F) x+deriv F x)/2) t := by
  have he := d.smoothedDensity_hasDerivAt_time K t ht x
  rwa [d.smoothedFlux_decomposition K t] at he

/-- Gaussian regularization is strictly positive, smooth in space, periodic,
and has mass one at EVERY time. These facts alone do not give positivity or
classical regularity of its limit as ε tends to zero. -/
theorem gaussian_smoothedDensity_properties (d : SmoothPeriodicScalarInput)
    (ε : ℝ) (he : 0<ε) (t : ℝ) :
    let K := ScalarPeriodicKernel.gaussian d.L ε d.hL he
    ContDiff ℝ ∞ (d.smoothedDensity K t) ∧
      Function.Periodic (d.smoothedDensity K t) d.L ∧
      (∀ x, 0<d.smoothedDensity K t x) ∧
      (∫ x in Icc 0 d.L, d.smoothedDensity K t x)=1 := by
  let K := ScalarPeriodicKernel.gaussian d.L ε d.hL he
  exact ⟨d.smoothedDensity_smooth_space K t,K.average_periodic (d.weakLaw t),
    K.average_positive (periodicGaussian_positive d.L ε d.hL he) (d.weakLaw t),
    K.average_mass d.hL (fun c => periodicGaussian_shift_mass d.L ε c d.hL he) (d.weakLaw t)⟩

end SmoothPeriodicScalarInput
end
end LSV
