import LSV.CoefficientMollifierBounds

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The G0 estimates for weak derivatives are only almost everywhere.
A single measurable modification realizes all positive growth exponents
pointwise. The exceptional set is countable, not an uncountable union. -/
theorem ae_subgaussian_growth_representative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f Y : Ω → ℝ) (hf : Measurable f) (hY : Measurable Y)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂μ, |f z| ≤ C*Real.exp (e*(Y z)^2)) :
    ∃ g : Ω → ℝ, Measurable g ∧ g =ᵐ[μ] f ∧
      ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
        ∀ z, |g z| ≤ C*Real.exp (e*(Y z)^2) := by
  have hn (n : ℕ) := hg (1/((n:ℝ)+1)) (by positivity)
  choose C hC hbound using hn
  let s : Set Ω := {z | ∀ n : ℕ, |f z| ≤ C n*Real.exp ((1/((n:ℝ)+1))*(Y z)^2)}
  have hs : MeasurableSet s := by
    simp only [s,Set.ofPred_forall]
    exact MeasurableSet.iInter (fun n => measurableSet_le
      (continuous_abs.measurable.comp hf) (by fun_prop))
  have hae : ∀ᵐ z ∂μ, z ∈ s := ae_all_iff.mpr hbound
  refine ⟨s.indicator f,hf.indicator hs,?_,?_⟩
  · filter_upwards [hae] with z hz
    exact indicator_of_mem hz f
  · intro e he
    have hlim : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds he)).exists
    refine ⟨C n,hC n,?_⟩
    intro z
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz f]
      apply (hz n).trans
      apply mul_le_mul_of_nonneg_left _ (hC n)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _))
    · rw [indicator_of_notMem hz f,abs_zero]
      exact mul_nonneg (hC n) (Real.exp_pos _).le

theorem factor_derivative_growth_representative (D : ℝ × ℝ → ℝ)
    (hm : Measurable D)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z : ℝ × ℝ ∂volume, |D z| ≤ C*Real.exp (e*z.2^2)) :
    ∃ D₀ : ℝ × ℝ → ℝ, Measurable D₀ ∧ D₀ =ᵐ[volume] D ∧ FactorSubGaussianGrowth D₀ := by
  obtain ⟨D₀,hm₀,heq,hbound⟩ := ae_subgaussian_growth_representative volume D Prod.snd hm measurable_snd hg
  refine ⟨D₀,hm₀,heq,?_⟩
  intro e he
  obtain ⟨C,hC,hb⟩ := hbound e he
  exact ⟨C,hC,fun t y => hb (t,y)⟩

end
end LSV
