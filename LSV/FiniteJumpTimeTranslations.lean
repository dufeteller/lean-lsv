import LSV.FiniteMomentVariation

open MeasureTheory Set
open scoped BigOperators
namespace LSV
noncomputable section

def rightHeaviside (a t : ℝ) : ℝ := if a < t then 1 else 0

/-- The difference of switches is the indicator of its genuine crossing
interval, including its endpoints with the chosen convention. -/
theorem rightHeaviside_translation (a h t : ℝ) (hh : 0 ≤ h) :
    rightHeaviside a (t+h)-rightHeaviside a t=(Ioc (a-h) a).indicator (fun _ => (1:ℝ)) t := by
  by_cases hat : a < t
  · have hah : a < t+h := by linarith
    have hn : t ∉ Ioc (a-h) a := by intro ht; linarith [ht.2]
    simp [rightHeaviside,hat,hah,Set.indicator_of_notMem hn]
  · have hta : t ≤ a := le_of_not_gt hat
    by_cases hah : a < t+h
    · have ht : t ∈ Ioc (a-h) a := ⟨by linarith,hta⟩
      simp [rightHeaviside,hat,hah,Set.indicator_of_mem ht]
    · have hn : t ∉ Ioc (a-h) a := by intro ht; linarith [ht.1]
      simp [rightHeaviside,hat,hah,Set.indicator_of_notMem hn]

theorem heaviside_jump_translation_integrable (a J h : ℝ) (hh : 0 ≤ h) :
    Integrable (fun t => J*(rightHeaviside a (t+h)-rightHeaviside a t)) volume ∧
    (∫ t, |J*(rightHeaviside a (t+h)-rightHeaviside a t)|)=h*|J| := by
  have he : (fun t => J*(rightHeaviside a (t+h)-rightHeaviside a t))=
      (Ioc (a-h) a).indicator (fun _ => J) := by
    funext t
    rw [rightHeaviside_translation a h t hh]
    by_cases ht : t ∈ Ioc (a-h) a <;> simp [ht]
  have hconst : IntegrableOn (fun _ : ℝ => J) (Icc (a-h) a) volume := continuous_const.integrableOn_Icc
  have hi := (hconst.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  refine ⟨by rw [he]; exact hi,?_⟩
  simp_rw [show ∀ t, J*(rightHeaviside a (t+h)-rightHeaviside a t)=
    (Ioc (a-h) a).indicator (fun _ => J) t from fun t => congrFun he t]
  have heabs : (fun t => |(Ioc (a-h) a).indicator (fun _ : ℝ => J) t|)=
      (Ioc (a-h) a).indicator (fun _ => |J|) := by
    funext t
    by_cases ht : t ∈ Ioc (a-h) a <;> simp [ht]
  rw [heabs,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a-h ≤ a),intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- A finite step interpolant with constant tails. Its jumps will be the
actual moments of the constructed density trajectory. -/
def finiteJumpPath {N : ℕ} (initial : ℝ) (times jumps : Fin N → ℝ) (t : ℝ) : ℝ :=
  initial+∑ i, jumps i*rightHeaviside (times i) t

theorem finiteJumpPath_translation {N : ℕ} (initial : ℝ) (times jumps : Fin N → ℝ)
    (h : ℝ) (hh : 0 ≤ h) :
    Integrable (fun t => finiteJumpPath initial times jumps (t+h)-finiteJumpPath initial times jumps t) volume ∧
    (∫ t, |finiteJumpPath initial times jumps (t+h)-finiteJumpPath initial times jumps t|) ≤
      h*(∑ i, |jumps i|) := by
  have hi (i : Fin N) := heaviside_jump_translation_integrable (times i) (jumps i) h hh
  have he : (fun t => finiteJumpPath initial times jumps (t+h)-finiteJumpPath initial times jumps t)=
      (fun t => ∑ i, jumps i*(rightHeaviside (times i) (t+h)-rightHeaviside (times i) t)) := by
    funext t
    dsimp [finiteJumpPath]
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  have hsum : Integrable (fun t => ∑ i, jumps i*(rightHeaviside (times i) (t+h)-rightHeaviside (times i) t)) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (hi i).1)
  have htotal : Integrable (fun t => finiteJumpPath initial times jumps (t+h)-finiteJumpPath initial times jumps t) volume := by
    rw [he]; exact hsum
  refine ⟨htotal,?_⟩
  have habs : Integrable (fun t => ∑ i, |jumps i*(rightHeaviside (times i) (t+h)-rightHeaviside (times i) t)|) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (hi i).1.abs)
  have hb (t : ℝ) : |finiteJumpPath initial times jumps (t+h)-finiteJumpPath initial times jumps t| ≤
      ∑ i, |jumps i*(rightHeaviside (times i) (t+h)-rightHeaviside (times i) t)| := by
    rw [congrFun he t]
    exact Finset.abs_sum_le_sum_abs _ _
  have hbound := integral_mono htotal.abs habs hb
  rw [integral_finsetSum Finset.univ (fun i _ => (hi i).1.abs)] at hbound
  simp_rw [fun i => (hi i).2] at hbound
  rw [← Finset.mul_sum] at hbound
  exact hbound
end
end LSV
