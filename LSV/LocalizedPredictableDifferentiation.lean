import LSV.IntervalAverageDifferentiation

open MeasureTheory Set Filter IsUnifLocDoublingMeasure
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A preceding interval whose distance to the differentiation point is at
most its length is a genuine Vitali set. -/
theorem previous_interval_mem_vitali_at (x a b : ℝ)
    (hab : a<b) (hbx : b≤x) (hxb : x≤b+(b-a)) :
    Icc a b∈(vitaliFamily (volume:Measure ℝ) 3).setsAt x := by
  rw [Real.Icc_eq_closedBall]
  apply closedBall_mem_vitaliFamily_of_dist_le_mul
  · rw [Real.dist_eq]
    apply abs_le.mpr
    constructor <;> linarith
  · linarith

theorem previous_shrinking_intervals_tendsto_vitali (x : ℝ) (a b : ℕ→ℝ)
    (hab : ∀n,a n<b n) (hbx : ∀n,b n≤x) (hxb : ∀n,x≤b n+(b n-a n))
    (hsize : Tendsto (fun n=>b n-a n) atTop (𝓝 0)) :
    Tendsto (fun n=>Icc (a n) (b n)) atTop
      ((vitaliFamily (volume:Measure ℝ) 3).filterAt x) := by
  apply (VitaliFamily.tendsto_filterAt_iff _).mpr
  refine ⟨Eventually.of_forall (fun n=>previous_interval_mem_vitali_at x (a n) (b n)
    (hab n) (hbx n) (hxb n)),?_⟩
  intro ε hε
  filter_upwards [(tendsto_order.mp hsize).2 (ε/2) (by positivity)] with n hn
  rw [Real.closedBall_eq_Icc]
  exact Icc_subset_Icc (by linarith [hxb n]) (by linarith [hbx n])

/-- Lebesgue differentiation along delayed mesh cells. No continuity in time
is required and the averaging interval ends before the evaluation time. -/
theorem ae_tendsto_previous_interval_average (f : ℝ→ℝ) (hf : LocallyIntegrable f volume) :
    ∀ᵐx∂volume,∀a b:ℕ→ℝ,
      (∀n,a n<b n)→(∀n,b n≤x)→(∀n,x≤b n+(b n-a n))→
      Tendsto (fun n=>b n-a n) atTop (𝓝 0)→
      Tendsto (fun n=>(b n-a n)⁻¹*(∫r in Ioc (a n) (b n),f r)) atTop (𝓝 (f x)) := by
  filter_upwards [(vitaliFamily (volume:Measure ℝ) 3).ae_tendsto_average hf] with x hx
  intro a b hab hbx hxb hsize
  have ht:=hx.comp (previous_shrinking_intervals_tendsto_vitali x a b hab hbx hxb hsize)
  have he (n : ℕ) : (⨍r in Icc (a n) (b n),f r)=
      (b n-a n)⁻¹*(∫r in Ioc (a n) (b n),f r) := by
    simp only [average_eq,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_pos.mpr (hab n)).le,smul_eq_mul,integral_Icc_eq_integral_Ioc]
  simpa only [Function.comp_def,he] using ht

end
end LSV
