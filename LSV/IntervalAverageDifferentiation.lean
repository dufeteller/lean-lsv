import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set Filter IsUnifLocDoublingMeasure
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Intervals containing the differentiation point belong to the one-dimensional
Vitali family, including when that point lies at an endpoint. -/
theorem interval_mem_vitali_at (x a b : ℝ) (hab : a<b) (hax : a≤x) (hxb : x≤b) :
    Icc a b∈(vitaliFamily (volume:Measure ℝ) 1).setsAt x := by
  rw [Real.Icc_eq_closedBall]
  apply closedBall_mem_vitaliFamily_of_dist_le_mul
  · rw [one_mul,Real.dist_eq]
    apply abs_le.mpr
    constructor <;> linarith
  · linarith

theorem shrinking_intervals_tendsto_vitali (x : ℝ) (a b : ℕ → ℝ)
    (hab : ∀ n,a n<b n) (hax : ∀ n,a n≤x) (hxb : ∀ n,x≤b n)
    (hsize : Tendsto (fun n => b n-a n) atTop (𝓝 0)) :
    Tendsto (fun n => Icc (a n) (b n)) atTop
      ((vitaliFamily (volume:Measure ℝ) 1).filterAt x) := by
  apply (VitaliFamily.tendsto_filterAt_iff _).mpr
  refine ⟨Eventually.of_forall (fun n => interval_mem_vitali_at x (a n) (b n) (hab n) (hax n) (hxb n)),?_⟩
  intro ε hε
  filter_upwards [(tendsto_order.mp hsize).2 ε hε] with n hn
  rw [Real.closedBall_eq_Icc]
  exact Icc_subset_Icc (by linarith [hxb n]) (by linarith [hax n])

/-- Lebesgue differentiation along arbitrary positive-length intervals
containing the point. In particular it applies to deterministic mesh cells
for a merely Borel time coefficient. -/
theorem ae_tendsto_interval_average (f : ℝ → ℝ) (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, ∀ a b : ℕ → ℝ,
      (∀ n,a n<b n) → (∀ n,a n≤x) → (∀ n,x≤b n) →
      Tendsto (fun n => b n-a n) atTop (𝓝 0) →
      Tendsto (fun n => (b n-a n)⁻¹*(∫ r in Ioc (a n) (b n),f r)) atTop (𝓝 (f x)) := by
  filter_upwards [(vitaliFamily (volume:Measure ℝ) 1).ae_tendsto_average hf] with x hx
  intro a b hab hax hxb hsize
  have ht := hx.comp (shrinking_intervals_tendsto_vitali x a b hab hax hxb hsize)
  have he (n : ℕ) : (⨍ r in Icc (a n) (b n),f r)=
      (b n-a n)⁻¹*(∫ r in Ioc (a n) (b n),f r) := by
    simp only [average_eq,Measure.real,Measure.restrict_apply_univ,
      Real.volume_Icc,ENNReal.toReal_ofReal (sub_pos.mpr (hab n)).le,
      smul_eq_mul,integral_Icc_eq_integral_Ioc]
  simpa only [Function.comp_def,he] using ht

end
end LSV
