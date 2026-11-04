import LSV.SelectedDensityL1

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Exact L1 cost of moving a jump in time, including both orderings. -/
theorem heaviside_threshold_distance (a b J : ℝ) :
    Integrable (fun t => J*(rightHeaviside a t-rightHeaviside b t)) volume ∧
    (∫ t, |J*(rightHeaviside a t-rightHeaviside b t)|)=|a-b| *|J| := by
  have forward (a b : ℝ) (hab : a ≤ b) :
      Integrable (fun t => J*(rightHeaviside a t-rightHeaviside b t)) volume ∧
      (∫ t, |J*(rightHeaviside a t-rightHeaviside b t)|)=(b-a)*|J| := by
    have hh := heaviside_jump_translation_integrable b J (b-a) (sub_nonneg.mpr hab)
    have he : (fun t => J*(rightHeaviside b (t+(b-a))-rightHeaviside b t))=
        (fun t => J*(rightHeaviside a t-rightHeaviside b t)) := by
      funext t
      have ht : b < t+(b-a) ↔ a < t := by constructor <;> intro h <;> linarith
      simp only [rightHeaviside,ht]
    simp_rw [show ∀ t, J*(rightHeaviside b (t+(b-a))-rightHeaviside b t)=J*(rightHeaviside a t-rightHeaviside b t) from fun t => congrFun he t] at hh
    exact hh
  by_cases hab : a ≤ b
  · have hh := forward a b hab
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    rw [show -(a-b)=b-a by ring]
    exact hh
  · have hba := le_of_not_ge hab
    obtain ⟨hi,hb⟩ := forward b a hba
    have hneg : Integrable (fun t => J*(rightHeaviside a t-rightHeaviside b t)) volume := by
      apply hi.neg.congr
      exact ae_of_all _ (fun t => by change -(J*(rightHeaviside b t-rightHeaviside a t))=_; ring)
    refine ⟨hneg,?_⟩
    have he : (fun t => |J*(rightHeaviside a t-rightHeaviside b t)|)=
        (fun t => |J*(rightHeaviside b t-rightHeaviside a t)|) := by
      funext t
      rw [abs_mul,abs_sub_comm,← abs_mul]
    rw [he,hb,abs_of_nonneg (sub_nonneg.mpr hba)]

/-- A finite-dimensional time approximation with an explicit L1 error.
N is the original grid size; M is the fixed coarse approximation size. -/
theorem finiteJumpPath_coarse_error {N M : ℕ} (initial : ℝ)
    (times jumps : Fin N → ℝ) (centers : Fin M → ℝ) (assign : Fin N → Fin M)
    (δ : ℝ) (hδ : ∀ i, |times i-centers (assign i)| ≤ δ) :
    Integrable (fun t => finiteJumpPath initial times jumps t-
      finiteJumpPath initial (fun i => centers (assign i)) jumps t) volume ∧
    (∫ t, |finiteJumpPath initial times jumps t-
      finiteJumpPath initial (fun i => centers (assign i)) jumps t|) ≤
      δ*(∑ i, |jumps i|) := by
  have hi (i : Fin N) := heaviside_threshold_distance (times i) (centers (assign i)) (jumps i)
  have he : (fun t => finiteJumpPath initial times jumps t-
      finiteJumpPath initial (fun i => centers (assign i)) jumps t)=
      (fun t => ∑ i, jumps i*(rightHeaviside (times i) t-rightHeaviside (centers (assign i)) t)) := by
    funext t
    simp only [finiteJumpPath,mul_sub,Finset.sum_sub_distrib]
    ring
  have hsum := integrable_finsetSum Finset.univ (fun i _ => (hi i).1)
  have hAbs := integrable_finsetSum Finset.univ (fun i _ => (hi i).1.abs)
  refine ⟨by rw [he]; exact hsum,?_⟩
  simp_rw [show ∀ t, finiteJumpPath initial times jumps t-finiteJumpPath initial (fun i => centers (assign i)) jumps t = _ from fun t => congrFun he t]
  have hb := integral_mono hsum.abs hAbs (fun t => Finset.abs_sum_le_sum_abs _ _)
  rw [integral_finsetSum Finset.univ (fun i _ => (hi i).1.abs)] at hb
  simp_rw [fun i => (hi i).2] at hb
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (hδ i) (abs_nonneg (jumps i)))
  rw [← Finset.mul_sum] at hm
  exact hb.trans hm

/-- The coarse path really belongs to the span of M fixed switches, even
when N varies and many original jumps occupy the same coarse bin. -/
theorem finiteJumpPath_coarse_span {N M : ℕ} (initial : ℝ) (jumps : Fin N → ℝ)
    (centers : Fin M → ℝ) (assign : Fin N → Fin M) (t : ℝ) :
    finiteJumpPath initial (fun i => centers (assign i)) jumps t=
      initial+∑ k : Fin M, (∑ i : Fin N, if assign i=k then jumps i else 0)*rightHeaviside (centers k) t := by
  simp only [finiteJumpPath,Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp
/-- A fixed finite set of time centers exists before the original grid is
chosen. Compactness here is only that of a real closed interval. -/
theorem compact_time_centers (T δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∃ centers : Fin M → ℝ, ∀ t ∈ Icc 0 T, ∃ k, |t-centers k| ≤ δ := by
  classical
  obtain ⟨s,_,hs,hcover⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) T)).finite_cover_balls hδ
  letI : Fintype s := hs.fintype
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s,fun k => (e.symm k).val,?_⟩
  intro t ht
  have hh := hcover ht
  simp only [Set.mem_iUnion,Metric.mem_ball,Real.dist_eq] at hh
  obtain ⟨c,hc,hd⟩ := hh
  refine ⟨e ⟨c,hc⟩,?_⟩
  simpa only [Equiv.symm_apply_apply] using hd.le

/-- Coarse jump coefficients inherit the total-variation bound; the
original number of jumps does not affect the coefficient range. -/
theorem coarse_jump_coefficient_bound {N M : ℕ} (jumps : Fin N → ℝ)
    (assign : Fin N → Fin M) (k : Fin M) :
    |∑ i : Fin N, if assign i=k then jumps i else 0| ≤ ∑ i : Fin N, |jumps i| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> simp [abs_nonneg]
/-- Constructing the coarse centers and their assignment closes the time
approximation without presupposing a grid independent of N. -/
theorem finiteJumpPath_uniform_coarse_approximation (T δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∃ centers : Fin M → ℝ, ∀ N : ℕ, ∀ (times jumps : Fin N → ℝ),
      (∀ i, times i ∈ Icc 0 T) → ∀ initial : ℝ, ∃ assign : Fin N → Fin M,
      Integrable (fun t => finiteJumpPath initial times jumps t-
        finiteJumpPath initial (fun i => centers (assign i)) jumps t) volume ∧
      (∫ t, |finiteJumpPath initial times jumps t-
        finiteJumpPath initial (fun i => centers (assign i)) jumps t|) ≤ δ*(∑ i, |jumps i|) := by
  classical
  obtain ⟨M,centers,hcover⟩ := compact_time_centers T δ hδ
  refine ⟨M,centers,?_⟩
  intro N times jumps ht initial
  have hh (i : Fin N) := hcover (times i) (ht i)
  choose assign ha using hh
  exact ⟨assign,finiteJumpPath_coarse_error initial times jumps centers assign δ ha⟩
end
end LSV
