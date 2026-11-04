import LSV.UniformGridItoApproximation
import LSV.WeightedProducts

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Finite energy on a shorter time interval follows by restriction. No
pointwise bound on the integrand is needed. -/
theorem timeLaw_memLp_prefix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (T t : ℝ) (ht : t≤T) (F : ℝ → Ω → ℝ)
    (hF : MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 T)))) :
    MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 t))) :=
  hF.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht) le_rfl))

/-- Mean-square convergence of arbitrary finite-energy integrands restricts
to every deterministic prefix. -/
theorem timeLaw_square_error_prefix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (T t : ℝ) (ht : t≤T)
    (Fn : ℕ → ℝ → Ω → ℝ) (F : ℝ → Ω → ℝ)
    (hFn : ∀n,MemLp (fun w : Ω × ℝ=>Fn n w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 T))))
    (hF : MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 T))))
    (he : Tendsto (fun n=>∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2
      ∂μ.prod (volume.restrict (Ioc 0 T))) atTop (𝓝 0)) :
    Tendsto (fun n=>∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2
      ∂μ.prod (volume.restrict (Ioc 0 t))) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>integral_nonneg (fun w=>sq_nonneg _)) _ he
  intro n
  exact integral_mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht) le_rfl))
    (ae_of_all _ (fun w=>sq_nonneg _)) ((hFn n).sub hF).integrable_sq

/-- The time-law energy convergence used in Itô isometry, with only L2
integrability in place of the former uniform bound on the limit integrand. -/
theorem timeLaw_energy_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (T t : ℝ) (ht : t≤T)
    (Fn : ℕ → ℝ → Ω → ℝ) (F : ℝ → Ω → ℝ)
    (hFn : ∀n,MemLp (fun w : Ω × ℝ=>Fn n w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 T))))
    (hF : MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 T))))
    (he : Tendsto (fun n=>∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2
      ∂μ.prod (volume.restrict (Ioc 0 T))) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ω,(∫s in Ioc 0 t,(Fn n s ω)^2) ∂μ) atTop
      (𝓝 (∫ω,(∫s in Ioc 0 t,(F s ω)^2) ∂μ)) := by
  have hn n:=timeLaw_memLp_prefix μ T t ht (Fn n) (hFn n)
  have hf:=timeLaw_memLp_prefix μ T t ht F hF
  have h:=integral_square_tendsto_of_L2 (μ.prod (volume.restrict (Ioc 0 t))) _ _ hn hf
    (timeLaw_square_error_prefix μ T t ht Fn F hFn hF he)
  have hen n : (∫w : Ω × ℝ,(Fn n w.2 w.1)^2 ∂μ.prod (volume.restrict (Ioc 0 t)))=
      ∫ω,(∫s in Ioc 0 t,(Fn n s ω)^2) ∂μ := integral_prod _ (hn n).integrable_sq
  have hef : (∫w : Ω × ℝ,(F w.2 w.1)^2 ∂μ.prod (volume.restrict (Ioc 0 t)))=
      ∫ω,(∫s in Ioc 0 t,(F s ω)^2) ∂μ := integral_prod _ hf.integrable_sq
  simpa only [hen,hef] using h

/-- Truncation does not increase absolute value. -/
theorem clip_abs_le_self (R x : ℝ) (hR : 0≤R) : |clip R x|≤|x| := by
  rw [abs_le]
  constructor
  · exact le_max_of_le_right (le_min (neg_abs_le x) (by linarith [abs_nonneg x]))
  · exact max_le (by linarith [abs_nonneg x]) ((min_le_left x R).trans (le_abs_self x))

/-- Explicit bounded truncations approximate every finite-energy integrand
in mean square, on arbitrary measure spaces. This is not a hypothesis about
the existence or convergence of stochastic integrals. -/
theorem clip_square_error_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → ℝ) (hF : MemLp F 2 μ) :
    Tendsto (fun n : ℕ=>∫ω,(clip (n+1:ℝ) (F ω)-F ω)^2 ∂μ) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun ω=>(clip (n+1:ℝ) (F ω)-F ω)^2) μ :=
    (((continuous_clip (n+1:ℝ)).comp_aestronglyMeasurable hF.aestronglyMeasurable).sub
      hF.aestronglyMeasurable).pow 2
  have hdom (n : ℕ) : ∀ᵐ ω ∂μ,‖(clip (n+1:ℝ) (F ω)-F ω)^2‖≤(F ω)^2 := by
    exact ae_of_all _ (fun ω=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have h:=clip_error_le_abs (n+1:ℝ) (F ω) (by positivity)
      have h2:=pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa only [sq_abs,sub_sq_comm] using h2)
  have hlim : ∀ᵐ ω ∂μ,Tendsto (fun n : ℕ=>(clip (n+1:ℝ) (F ω)-F ω)^2) atTop (𝓝 0) := by
    apply ae_of_all
    intro ω
    obtain ⟨N,hN⟩:=exists_nat_gt |F ω|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnn : (N:ℝ)≤n:=by exact_mod_cast hn
    rw [clip_eq _ _ (by linarith),sub_self,zero_pow (by norm_num)]
  have h:=tendsto_integral_of_dominated_convergence (μ:=μ) (fun ω=>(F ω)^2)
    hm hF.integrable_sq hdom hlim
  simpa only [integral_zero] using h

end
end LSV
