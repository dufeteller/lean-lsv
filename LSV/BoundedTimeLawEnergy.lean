import LSV.UniformStepBrownianEnergy
import LSV.L2IntegralCompletion

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem bounded_time_square_integrable {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ) (F : ℝ → Ω → ℝ)
    (hF : Measurable (fun p : ℝ × Ω => F p.1 p.2))
    (C : ℝ) (hb : ∀ s ω,|F s ω|≤C) (ω : Ω) :
    IntegrableOn (fun s => (F s ω)^2) (Ioc 0 T) := by
  apply (integrable_const (C^2)).mono'
    ((hF.comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
  exact ae_of_all _ (fun s => by
    change ‖(F s ω)^2‖≤C^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb s ω) 2)

theorem bounded_time_square_bounds {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ) (hT : 0≤T) (F : ℝ → Ω → ℝ)
    (hF : Measurable (fun p : ℝ × Ω => F p.1 p.2))
    (C : ℝ) (hb : ∀ s ω,|F s ω|≤C) (ω : Ω) :
    0≤(∫ s in Ioc 0 T,(F s ω)^2) ∧ (∫ s in Ioc 0 T,(F s ω)^2)≤C^2*T := by
  refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  have he := integral_mono (bounded_time_square_integrable T F hF C hb ω)
    (integrable_const (C^2)) (fun s => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb s ω) 2)
  simpa only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hT,mul_comm] using he

theorem bounded_time_law_square_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : ℝ) (hT : 0≤T) (F : ℝ → Ω → ℝ)
    (hF : Measurable (fun p : ℝ × Ω => F p.1 p.2))
    (C : ℝ) (hb : ∀ s ω,|F s ω|≤C) :
    Integrable (fun ω => ∫ s in Ioc 0 T,(F s ω)^2) μ := by
  apply (integrable_const (C^2*T)).mono'
    (hF.pow_const 2).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  exact ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (bounded_time_square_bounds T hT F hF C hb ω).1]
    exact (bounded_time_square_bounds T hT F hF C hb ω).2)

/-- A triangle estimate in actual time-law energy, with all integrability
proved from boundedness and measurability. -/
theorem bounded_time_law_square_triangle {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : ℝ) (hT : 0≤T)
    (F G J : ℝ → Ω → ℝ)
    (hF : Measurable (fun p : ℝ × Ω => F p.1 p.2))
    (hG : Measurable (fun p : ℝ × Ω => G p.1 p.2))
    (hJ : Measurable (fun p : ℝ × Ω => J p.1 p.2))
    (C D E : ℝ) (hbF : ∀ s ω,|F s ω|≤C) (hbG : ∀ s ω,|G s ω|≤D)
    (hbJ : ∀ s ω,|J s ω|≤E) :
    (∫ ω,(∫ s in Ioc 0 T,(F s ω-G s ω)^2) ∂μ)≤
      2*(∫ ω,(∫ s in Ioc 0 T,(F s ω-J s ω)^2) ∂μ)+
      2*(∫ ω,(∫ s in Ioc 0 T,(G s ω-J s ω)^2) ∂μ) := by
  have hFG (s ω) : |F s ω-G s ω|≤C+D := (abs_sub _ _).trans (add_le_add (hbF s ω) (hbG s ω))
  have hFJ (s ω) : |F s ω-J s ω|≤C+E := (abs_sub _ _).trans (add_le_add (hbF s ω) (hbJ s ω))
  have hGJ (s ω) : |G s ω-J s ω|≤D+E := (abs_sub _ _).trans (add_le_add (hbG s ω) (hbJ s ω))
  have hiF := bounded_time_law_square_integrable μ T hT _ (hF.sub hJ) (C+E) hFJ
  have hiG := bounded_time_law_square_integrable μ T hT _ (hG.sub hJ) (D+E) hGJ
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hiF.const_mul 2) (hiG.const_mul 2)]
  apply integral_mono (bounded_time_law_square_integrable μ T hT _ (hF.sub hG) (C+D) hFG)
    ((hiF.const_mul 2).add (hiG.const_mul 2))
  intro ω
  dsimp only [Pi.add_apply]
  have htF := bounded_time_square_integrable T _ (hF.sub hJ) (C+E) hFJ ω
  have htG := bounded_time_square_integrable T _ (hG.sub hJ) (D+E) hGJ ω
  rw [← integral_const_mul,← integral_const_mul,← integral_add (htF.const_mul 2) (htG.const_mul 2)]
  apply integral_mono (bounded_time_square_integrable T _ (hF.sub hG) (C+D) hFG ω)
    ((htF.const_mul 2).add (htG.const_mul 2))
  intro s
  change (F s ω-G s ω)^2≤2*(F s ω-J s ω)^2+2*(G s ω-J s ω)^2
  nlinarith [sq_nonneg (F s ω+G s ω-2*J s ω)]

/-- Mean-square convergence is precisely convergence in the real L2 space. -/
theorem tendsto_toLp_of_square_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n,MemLp (X n) 2 μ) (hY : MemLp Y 2 μ)
    (he : Tendsto (fun n => ∫ ω,(X n ω-Y ω)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hX n).toLp (X n)) atTop (𝓝 (hY.toLp Y)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh := he.sqrt
  simp_rw [← realL2_toLp_dist_sq μ _ _ (hX _) hY,Real.sqrt_sq dist_nonneg] at hh
  simpa only [Real.sqrt_zero] using hh

end
end LSV
