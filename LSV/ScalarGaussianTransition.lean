import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A genuine Gaussian transition kernel, with state-dependent parameters. -/
def scalarGaussianKernel (m : ℝ → ℝ) (v : ℝ → ℝ≥0)
    (hm : Measurable m) (hv : Measurable v) : Kernel ℝ ℝ where
  toFun x := gaussianReal (m x) (v x)
  measurable' := measurable_gaussianReal.comp (hm.prodMk hv)

instance scalarGaussianKernel_markov (m : ℝ → ℝ) (v : ℝ → ℝ≥0)
    (hm : Measurable m) (hv : Measurable v) : IsMarkovKernel (scalarGaussianKernel m v hm hv) where
  isProbabilityMeasure x := by change IsProbabilityMeasure (gaussianReal (m x) (v x)); infer_instance

/-- A bound for mixtures which does not require any initial moment. -/
theorem gaussianPDFReal_uniform_bound (m : ℝ) (v : ℝ≥0) (c : ℝ)
    (hc : 0<c) (hv : c≤(v:ℝ)) (x : ℝ) :
    gaussianPDFReal m v x≤1/Real.sqrt (2*Real.pi*c) := by
  have hvpos : 0<(v:ℝ) := hc.trans_le hv
  have he : Real.exp (-(x-m)^2/(2*(v:ℝ)))≤1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  unfold gaussianPDFReal
  calc
    _ ≤ 1/Real.sqrt (2*Real.pi*(v:ℝ)) := by
      simpa only [one_div] using mul_le_of_le_one_right
        (inv_nonneg.mpr (Real.sqrt_nonneg (2*Real.pi*(v:ℝ)))) he
    _ ≤ _ := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv (by positivity)))

def scalarGaussianMixtureDensity (μ : ProbabilityMeasure ℝ) (m : ℝ → ℝ)
    (v : ℝ → ℝ≥0) (x : ℝ) : ℝ :=
  ∫ y,gaussianPDFReal (m y) (v y) x ∂(μ : Measure ℝ)

theorem scalarGaussianMixtureDensity_integrable_slice (μ : ProbabilityMeasure ℝ)
    (m : ℝ → ℝ) (v : ℝ → ℝ≥0) (hm : Measurable m) (hv : Measurable v)
    (c : ℝ) (hc : 0<c) (hvc : ∀ y,c≤(v y:ℝ)) (x : ℝ) :
    Integrable (fun y=>gaussianPDFReal (m y) (v y) x) (μ : Measure ℝ) := by
  apply Integrable.mono' (integrable_const (1/Real.sqrt (2*Real.pi*c)))
    ((measurable_uncurry_gaussianPDFReal.comp (hm.prodMk (hv.prodMk measurable_const))).aestronglyMeasurable)
  exact ae_of_all _ (fun y=>by
    change ‖gaussianPDFReal (m y) (v y) x‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact gaussianPDFReal_uniform_bound _ _ c hc (hvc y) x)

theorem scalarGaussianMixtureDensity_pos (μ : ProbabilityMeasure ℝ)
    (m : ℝ → ℝ) (v : ℝ → ℝ≥0) (hm : Measurable m) (hv : Measurable v)
    (c : ℝ) (hc : 0<c) (hvc : ∀ y,c≤(v y:ℝ)) (x : ℝ) :
    0<scalarGaussianMixtureDensity μ m v x := by
  have hp (y : ℝ) : 0<gaussianPDFReal (m y) (v y) x :=
    gaussianPDFReal_pos _ _ _ (by exact_mod_cast (hc.trans_le (hvc y)).ne')
  rw [scalarGaussianMixtureDensity,integral_pos_iff_support_of_nonneg (fun y=>(hp y).le)
    (scalarGaussianMixtureDensity_integrable_slice μ m v hm hv c hc hvc x)]
  have hs : Function.support (fun y=>gaussianPDFReal (m y) (v y) x)=univ := by
    ext y
    simp [Function.mem_support,(hp y).ne']
  simp [hs]

theorem scalarGaussianMixtureDensity_continuous (μ : ProbabilityMeasure ℝ)
    (m : ℝ → ℝ) (v : ℝ → ℝ≥0) (hm : Measurable m) (hv : Measurable v)
    (c : ℝ) (hc : 0<c) (hvc : ∀ y,c≤(v y:ℝ)) :
    Continuous (scalarGaussianMixtureDensity μ m v) := by
  apply continuous_of_dominated (bound:=fun _ : ℝ=>1/Real.sqrt (2*Real.pi*c))
  · intro x
    exact (scalarGaussianMixtureDensity_integrable_slice μ m v hm hv c hc hvc x).1
  · intro x
    exact ae_of_all _ (fun y=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussianPDFReal_uniform_bound _ _ c hc (hvc y) x)
  · exact integrable_const _
  · exact ae_of_all _ (fun y=>by unfold gaussianPDFReal; fun_prop)

/-- Tonelli identifies the explicit mixture with the actual next-step law.
Strict positivity here is a finite-step fact, not a lower bound uniform in
the time discretisation. -/
theorem scalarGaussianMixtureDensity_law (μ : ProbabilityMeasure ℝ)
    (m : ℝ → ℝ) (v : ℝ → ℝ≥0) (hm : Measurable m) (hv : Measurable v)
    (c : ℝ) (hc : 0<c) (hvc : ∀ y,c≤(v y:ℝ)) :
    volume.withDensity (fun x=>ENNReal.ofReal (scalarGaussianMixtureDensity μ m v x))=
      scalarGaussianKernel m v hm hv ∘ₘ (μ : Measure ℝ) := by
  ext s hs
  rw [withDensity_apply _ hs,Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
  simp only [scalarGaussianMixtureDensity]
  have he (x : ℝ) : ENNReal.ofReal (∫ y,gaussianPDFReal (m y) (v y) x ∂(μ : Measure ℝ))=
      ∫⁻ y,gaussianPDF (m y) (v y) x ∂(μ : Measure ℝ) := by
    exact ofReal_integral_eq_lintegral_ofReal
      (scalarGaussianMixtureDensity_integrable_slice μ m v hm hv c hc hvc x)
      (ae_of_all _ (fun y=>gaussianPDFReal_nonneg _ _ _))
  simp_rw [he]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro y
    exact (gaussianReal_apply (m y) (by exact_mod_cast (hc.trans_le (hvc y)).ne') s).symm
  · exact (measurable_uncurry_gaussianPDF.comp
      ((hm.comp measurable_snd).prodMk ((hv.comp measurable_snd).prodMk measurable_fst))).aemeasurable

end
end LSV
