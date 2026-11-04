import LSV.ActualACTimeTest

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem exponentialPartial_abs_bound (N : ℕ) (x R : ℝ) (hx : |x|≤R) :
    |exponentialPartial N x|≤Real.exp R := by
  have hR : 0≤R := (abs_nonneg x).trans hx
  have hterm (k : ℕ) : |x^k/(Nat.factorial k : ℝ)|≤R^k/(Nat.factorial k : ℝ) := by
    rw [abs_div,abs_pow,abs_of_nonneg (show (0:ℝ)≤(Nat.factorial k :ℝ) by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx k) (by positivity)
  calc
    |exponentialPartial N x|≤∑ k ∈ Finset.range N, |x^k/(Nat.factorial k :ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ k ∈ Finset.range N, R^k/(Nat.factorial k :ℝ) :=
      Finset.sum_le_sum (fun k _ => hterm k)
    _≤∑' k : ℕ, R^k/(Nat.factorial k :ℝ) :=
      (Real.summable_pow_div_factorial R).sum_le_tsum _ (fun k _ => by positivity)
    _=Real.exp R := (exponentialPartial_hasSum R).tsum_eq

/-- Dominated convergence for the actual exponential polynomials under
an arbitrary integrable weight, including an unbounded generator weight.
The common dominating function is derived from the factorial majorant. -/
theorem exponentialPartial_weighted_integral_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f A : Ω → ℝ) (R : ℝ) (k : ℕ)
    (hf : AEStronglyMeasurable f μ) (hA : Integrable A μ)
    (hb : ∀ᵐ x ∂μ, |f x|≤R) :
    (∀ n, Integrable (fun x => A x*exponentialPartial (n+k) (f x)) μ) ∧
    Integrable (fun x => A x*Real.exp (f x)) μ ∧
    Tendsto (fun n => ∫ x, A x*exponentialPartial (n+k) (f x) ∂μ)
      atTop (𝓝 (∫ x, A x*Real.exp (f x) ∂μ)) := by
  have hP (n : ℕ) : AEStronglyMeasurable (fun x => exponentialPartial (n+k) (f x)) μ := by
    unfold exponentialPartial
    fun_prop
  have hmajor : Integrable (fun x => |A x| * Real.exp R) μ := hA.abs.mul_const _
  have hbound (n : ℕ) : ∀ᵐ x ∂μ,
      ‖A x*exponentialPartial (n+k) (f x)‖≤|A x| * Real.exp R := by
    filter_upwards [hb] with x hx
    simpa only [Real.norm_eq_abs,abs_mul] using
      mul_le_mul_of_nonneg_left (exponentialPartial_abs_bound (n+k) (f x) R hx) (abs_nonneg _)
  have hi (n : ℕ) : Integrable (fun x => A x*exponentialPartial (n+k) (f x)) μ :=
    hmajor.mono' (hA.aestronglyMeasurable.mul (hP n)) (hbound n)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => A x*exponentialPartial (n+k) (f x)) atTop
      (𝓝 (A x*Real.exp (f x))) := by
    exact ae_of_all _ (fun x => (((exponentialPartial_hasSum (f x)).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat k)).const_mul (A x)))
  have hlimit : Integrable (fun x => A x*Real.exp (f x)) μ := by
    apply hmajor.mono' (hA.aestronglyMeasurable.mul
      (Real.continuous_exp.comp_aestronglyMeasurable hf))
    filter_upwards [hb] with x hx
    change ‖A x*Real.exp (f x)‖≤|A x| * Real.exp R
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)) (abs_nonneg _)
  refine ⟨hi,hlimit,?_⟩
  exact tendsto_integral_of_dominated_convergence (fun x => |A x| * Real.exp R)
    (fun n => (hi n).aestronglyMeasurable) hmajor hbound ht

/-- Both polynomial derivative jets can be passed through an integrable
generator source. Their weights need not have uniform sup norm. -/
theorem exponentialPartial_generator_integral_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f A B : Ω → ℝ) (R : ℝ) (hf : AEStronglyMeasurable f μ)
    (hA : Integrable A μ) (hB : Integrable B μ) (hb : ∀ᵐ x ∂μ, |f x|≤R) :
    (∀ n, Integrable (fun x => A x*exponentialPartial (n+1) (f x)+
      B x*exponentialPartial n (f x)) μ) ∧
    Integrable (fun x => (A x+B x)*Real.exp (f x)) μ ∧
    Tendsto (fun n => ∫ x, A x*exponentialPartial (n+1) (f x)+
      B x*exponentialPartial n (f x) ∂μ) atTop
      (𝓝 (∫ x, (A x+B x)*Real.exp (f x) ∂μ)) := by
  obtain ⟨hiA,hlA,htA⟩ := exponentialPartial_weighted_integral_tendsto μ f A R 1 hf hA hb
  obtain ⟨hiB,hlB,htB⟩ := exponentialPartial_weighted_integral_tendsto μ f B R 0 hf hB hb
  simp only [Nat.add_zero] at hiB htB
  have hi : ∀ n, Integrable (fun x => A x*exponentialPartial (n+1) (f x)+
      B x*exponentialPartial n (f x)) μ := fun n => (hiA n).add (hiB n)
  refine ⟨hi,?_,?_⟩
  · convert hlA.add hlB using 1
    funext x; simp only [Pi.add_apply]; ring
  · have ht := htA.add htB
    simp_rw [← integral_add (hiA _) (hiB _)] at ht
    have he : (∫ x, A x*Real.exp (f x) ∂μ)+(∫ x, B x*Real.exp (f x) ∂μ)=
        ∫ x, (A x+B x)*Real.exp (f x) ∂μ := by
      rw [← integral_add hlA hlB]
      congr 1; funext x; ring
    rw [he] at ht
    exact ht
end
end LSV
