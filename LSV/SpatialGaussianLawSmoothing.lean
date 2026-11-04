import LSV.GaussianInitialMixture
import LSV.NarrowContinuousKernel

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- A genuinely positive two-dimensional Gaussian approximate identity. -/
def spatialGaussianKernel (ε : ℝ) (z : ℝ×ℝ) : ℝ :=
  gaussianHeatKernel ε z.1*gaussianHeatKernel ε z.2

theorem spatialGaussianKernel_positive (ε : ℝ) (hε : 0<ε) (z : ℝ×ℝ) :
    0<spatialGaussianKernel ε z :=
  mul_pos (gaussianHeatKernel_pos ε z.1 hε) (gaussianHeatKernel_pos ε z.2 hε)

theorem spatialGaussianKernel_continuous (ε : ℝ) : Continuous (spatialGaussianKernel ε) := by
  unfold spatialGaussianKernel gaussianHeatKernel
  fun_prop

theorem spatialGaussianKernel_bound (ε : ℝ) (hε : 0<ε) (z : ℝ×ℝ) :
    ‖spatialGaussianKernel ε z‖≤spatialGaussianKernel ε 0 := by
  rw [Real.norm_of_nonneg (spatialGaussianKernel_positive ε hε z).le]
  exact mul_le_mul (gaussianHeatKernel_le_center ε z.1 hε)
    (gaussianHeatKernel_le_center ε z.2 hε) (gaussianHeatKernel_pos ε z.2 hε).le
    (gaussianHeatKernel_pos ε 0 hε).le

theorem spatialGaussianKernel_integrable_mass (ε : ℝ) (hε : 0<ε) :
    Integrable (spatialGaussianKernel ε) volume ∧ (∫ z,spatialGaussianKernel ε z ∂volume)=1 := by
  have hi:=gaussianHeatKernel_integrable ε hε
  refine ⟨hi.mul_prod hi,?_⟩
  change (∫ z : ℝ×ℝ,gaussianHeatKernel ε z.1*gaussianHeatKernel ε z.2
    ∂(volume : Measure ℝ).prod volume)=1
  rw [integral_prod_mul,gaussianHeatKernel_integral ε hε]
  norm_num

/-- Weighted smoothing of an arbitrary law. The weight need only be
integrable under that law, not bounded and not Lebesgue integrable. -/
def spatialGaussianLawWeight (μ : ProbabilityMeasure (ℝ×ℝ)) (ε : ℝ)
    (f : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  ∫ y,spatialGaussianKernel ε (z-y)*f y ∂(μ : Measure (ℝ×ℝ))

def spatialGaussianLawDensity (μ : ProbabilityMeasure (ℝ×ℝ)) (ε : ℝ) : ℝ×ℝ→ℝ :=
  spatialGaussianLawWeight μ ε (fun _=>1)

theorem spatialGaussianLawWeight_slice_integrable
    (μ : ProbabilityMeasure (ℝ×ℝ)) (ε : ℝ) (hε : 0<ε)
    (f : ℝ×ℝ→ℝ) (hf : Integrable f (μ : Measure (ℝ×ℝ))) (z : ℝ×ℝ) :
    Integrable (fun y=>spatialGaussianKernel ε (z-y)*f y) (μ : Measure (ℝ×ℝ)) :=
  hf.bdd_mul ((spatialGaussianKernel_continuous ε).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ (fun y=>spatialGaussianKernel_bound ε hε (z-y)))

theorem spatialGaussianLawDensity_positive
    (μ : ProbabilityMeasure (ℝ×ℝ)) (ε : ℝ) (hε : 0<ε) (z : ℝ×ℝ) :
    0<spatialGaussianLawDensity μ ε z := by
  have hi:=spatialGaussianLawWeight_slice_integrable μ ε hε (fun _=>1) (integrable_const 1) z
  simp only [mul_one] at hi
  change 0<∫ y,spatialGaussianKernel ε (z-y)*1 ∂(μ : Measure (ℝ×ℝ))
  simp only [mul_one]
  rw [integral_pos_iff_support_of_nonneg (fun y=>(spatialGaussianKernel_positive ε hε (z-y)).le) hi]
  have hs : Function.support (fun y=>spatialGaussianKernel ε (z-y))=univ:=by
    ext y
    simp only [Function.mem_support,mem_univ,iff_true]
    exact (spatialGaussianKernel_positive ε hε (z-y)).ne'
  rw [hs,measure_univ]
  exact zero_lt_one

theorem spatialGaussianLawWeight_integrable_mass
    (μ : ProbabilityMeasure (ℝ×ℝ)) (ε : ℝ) (hε : 0<ε)
    (f : ℝ×ℝ→ℝ) (hf : Measurable f) (hfi : Integrable f (μ : Measure (ℝ×ℝ))) :
    Integrable (spatialGaussianLawWeight μ ε f) volume ∧
      (∫ z,spatialGaussianLawWeight μ ε f z ∂volume)=∫ y,f y ∂(μ : Measure (ℝ×ℝ)) := by
  let F:=fun w : (ℝ×ℝ)×(ℝ×ℝ)=>spatialGaussianKernel ε (w.2-w.1)*f w.1
  have hK:=(spatialGaussianKernel_integrable_mass ε hε).1
  have hFm : Measurable F:=((spatialGaussianKernel_continuous ε).measurable.comp
    (measurable_snd.sub measurable_fst)).mul (hf.comp measurable_fst)
  have hFi : Integrable F ((μ : Measure (ℝ×ℝ)).prod volume):=by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun y=>(hK.comp_sub_right y).mul_const (f y)),?_⟩
    have he : (fun y=>∫ z,‖F (y,z)‖ ∂volume)=fun y=>(∫ z,‖spatialGaussianKernel ε z‖ ∂volume)*‖f y‖:=by
      funext y
      simp only [F,norm_mul]
      rw [integral_mul_const,
        integral_sub_right_eq_self (fun z : ℝ×ℝ=>‖spatialGaussianKernel ε z‖) y]
    rw [he]
    exact hfi.norm.const_mul _
  refine ⟨hFi.integral_prod_right,?_⟩
  calc
    _=∫ y,(∫ z,spatialGaussianKernel ε (z-y)*f y ∂volume) ∂(μ : Measure (ℝ×ℝ)):=
      (integral_integral_swap hFi).symm
    _=_:=by
      simp_rw [integral_mul_const,integral_sub_right_eq_self,
        (spatialGaussianKernel_integrable_mass ε hε).2,one_mul]

theorem spatialGaussianLawDensity_integrable_mass
    (μ : ProbabilityMeasure (ℝ×ℝ)) (ε : ℝ) (hε : 0<ε) :
    Integrable (spatialGaussianLawDensity μ ε) volume ∧
      (∫ z,spatialGaussianLawDensity μ ε z ∂volume)=1 := by
  simpa [spatialGaussianLawDensity] using
    spatialGaussianLawWeight_integrable_mass μ ε hε (fun _=>1) measurable_const (integrable_const 1)

/-- Joint measurability follows from the actual narrowly continuous law,
including for Borel unbounded weights. -/
theorem spatialGaussianLawWeight_joint_measurable
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q) (ε : ℝ)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f) :
    Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialGaussianLawWeight (q w.1) ε
      (fun y=>f (w.1,y)) w.2) := by
  have hm : Measurable (fun w : (ℝ×(ℝ×ℝ))×(ℝ×ℝ)=>
      spatialGaussianKernel ε (w.1.2-w.2)*f (w.1.1,w.2)):=
    ((spatialGaussianKernel_continuous ε).measurable.comp
      (measurable_fst.snd.sub measurable_snd)).mul
      (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ:=narrowContinuousKernel (fun w : ℝ×(ℝ×ℝ)=>q w.1) (hq.comp continuous_fst))).measurable

end
end LSV
