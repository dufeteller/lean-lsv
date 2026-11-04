import LSV.SpatialGaussianLawSmoothing

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- Duality for Gaussian smoothing with a signed integrable weight. Both
orders of integration are justified from the unit mass of the kernel and
the bounded test, not from a moment or a bound for the weight. -/
theorem spatialGaussianLawWeight_test_pairing
    (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ) (hA : 0<A)
    (f : ℝ×ℝ→ℝ) (hfm : Measurable f) (hfi : Integrable f (μ : Measure (ℝ×ℝ)))
    (φ : ℝ×ℝ→ℝ) (hφm : Measurable φ) (B : ℝ) (hb : ∀z,‖φ z‖≤B) :
    Integrable (fun z=>φ z*spatialGaussianLawWeight μ A f z) volume ∧
    Integrable (fun y=>f y*(∫z,spatialGaussianKernel A (z-y)*φ z)) (μ : Measure (ℝ×ℝ)) ∧
    (∫z,φ z*spatialGaussianLawWeight μ A f z)=
      ∫y,f y*(∫z,spatialGaussianKernel A (z-y)*φ z) ∂(μ : Measure (ℝ×ℝ)) := by
  let G:=fun w : (ℝ×ℝ)×(ℝ×ℝ)=>spatialGaussianKernel A (w.2-w.1)*f w.1
  have hK:=(spatialGaussianKernel_integrable_mass A hA).1
  have hGm : Measurable G:=((spatialGaussianKernel_continuous A).measurable.comp
    (measurable_snd.sub measurable_fst)).mul (hfm.comp measurable_fst)
  have hGi : Integrable G ((μ : Measure (ℝ×ℝ)).prod volume):=by
    apply (integrable_prod_iff hGm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun y=>(hK.comp_sub_right y).mul_const (f y)),?_⟩
    have he : (fun y=>∫z,‖G (y,z)‖)=fun y=>(∫z,‖spatialGaussianKernel A z‖)*‖f y‖:=by
      funext y
      simp only [G,norm_mul]
      rw [integral_mul_const,integral_sub_right_eq_self (fun z : ℝ×ℝ=>‖spatialGaussianKernel A z‖) y]
    rw [he]
    exact hfi.norm.const_mul _
  let P:=fun w : (ℝ×ℝ)×(ℝ×ℝ)=>φ w.2*G w
  have hPi : Integrable P ((μ : Measure (ℝ×ℝ)).prod volume):=by
    apply hGi.bdd_mul (hφm.comp measurable_snd).aestronglyMeasurable
    exact ae_of_all _ (fun w=>hb w.2)
  have hLeft (z : ℝ×ℝ) : (∫y,P (y,z) ∂(μ : Measure (ℝ×ℝ)))=
      φ z*spatialGaussianLawWeight μ A f z:=by
    dsimp only [P,G,spatialGaussianLawWeight]
    exact integral_const_mul _ _
  have hRight (y : ℝ×ℝ) : (∫z,P (y,z))=
      f y*(∫z,spatialGaussianKernel A (z-y)*φ z):=by
    simp only [P,G]
    rw [show (fun z=>φ z*(spatialGaussianKernel A (z-y)*f y))=
      fun z=>f y*(spatialGaussianKernel A (z-y)*φ z) by funext z;ring,integral_const_mul]
  refine ⟨?_,?_,?_⟩
  · exact hPi.integral_prod_right.congr (ae_of_all _ hLeft)
  · exact hPi.integral_prod_left.congr (ae_of_all _ hRight)
  · calc
      _=∫z,(∫y,P (y,z) ∂(μ : Measure (ℝ×ℝ))) ∂volume:=by simp only [hLeft]
      _=∫y,(∫z,P (y,z) ∂volume) ∂(μ : Measure (ℝ×ℝ)):= (integral_integral_swap hPi).symm
      _=_:=by simp only [hRight]

end
end LSV
