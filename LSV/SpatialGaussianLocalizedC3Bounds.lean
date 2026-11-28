import LSV.SpatialGaussianQuotientC3Bounds
import LSV.SpatialC2JetLinearity
import LSV.SpatialC2JetLocality
import LSV.SpatialCompactLocalization

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators NNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

namespace SpatialC1BoundAt
variable {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {B D : ℝ}

theorem add (hf : SpatialC1BoundAt f z B) (hg : SpatialC1BoundAt g z D) :
    SpatialC1BoundAt (fun x => f x+g x) z (B+D) := by
  refine ⟨hf.differentiable.add hg.differentiable,
    (norm_add_le _ _).trans (add_le_add hf.value_bound hg.value_bound), ?_⟩
  change ‖fderiv ℝ (f+g) z‖ ≤ _
  rw [fderiv_add hf.differentiable hg.differentiable]
  exact (norm_add_le _ _).trans (add_le_add hf.derivative_bound hg.derivative_bound)

theorem const_mul (hf : SpatialC1BoundAt f z B) (a : ℝ) :
    SpatialC1BoundAt (fun x => a*f x) z (|a| * B) := by
  refine ⟨hf.differentiable.const_mul a, ?_, ?_⟩
  · simpa only [norm_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left hf.value_bound (abs_nonneg a)
  · change ‖fderiv ℝ (a • f) z‖ ≤ _
    rw [fderiv_const_smul hf.differentiable a, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hf.derivative_bound (abs_nonneg a)

theorem const (a : ℝ) (z : ℝ × ℝ) : SpatialC1BoundAt (fun _ => a) z |a| := by
  exact ⟨differentiableAt_const a, le_rfl, by simp⟩

end SpatialC1BoundAt

/-- The product rule, including the actual third derivatives of its
Hessian entries, with a common bound for all six spatial jets. -/
theorem spatialTestJet_product_C1_bound (f g : ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : ℝ × ℝ) (A B : ℝ)
    (hfj : ∀j : Fin 6, SpatialC1BoundAt (spatialTestJet f j) z A)
    (hgj : ∀j : Fin 6, SpatialC1BoundAt (spatialTestJet g j) z B) :
    ∀j : Fin 6, SpatialC1BoundAt (spatialTestJet (fun x => f x*g x) j) z (8*A*B) := by
  have hAB : 0 ≤ A*B := mul_nonneg (hfj 0).nonnegative (hgj 0).nonnegative
  have hfirst (j : Fin 6) :=
    (((hfj j).mul (hgj 0)).add ((hfj 0).mul (hgj j))).mono
      (by nlinarith : 2*A*B+2*A*B ≤ 8*A*B)
  have hsecond (j k l : Fin 6) :=
    ((((hfj l).mul (hgj 0)).add ((hfj j).mul (hgj k))).add
      ((hfj k).mul (hgj j))).add ((hfj 0).mul (hgj l))
  have hsecond' (j k l : Fin 6) := (hsecond j k l).mono
    (by ring_nf; exact le_rfl : ((2*A*B+2*A*B)+2*A*B)+2*A*B ≤ 8*A*B)
  intro j
  fin_cases j
  · exact ((hfj 0).mul (hgj 0)).mono (by nlinarith)
  · have he := spatialDirectionalPartial_mul (1,0) f g
      (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))
    change spatialTestJet (fun x => f x*g x) 1 = _ at he
    change SpatialC1BoundAt (spatialTestJet (fun x => f x*g x) 1) z (8*A*B)
    rw [he]
    exact hfirst 1
  · have he := spatialDirectionalPartial_mul (0,1) f g
      (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))
    change spatialTestJet (fun x => f x*g x) 2 = _ at he
    change SpatialC1BoundAt (spatialTestJet (fun x => f x*g x) 2) z (8*A*B)
    rw [he]
    exact hfirst 2
  · have he := spatialDirectionalPartial_twice_mul (1,0) (1,0) f g hf hg
    change spatialTestJet (fun x => f x*g x) 3 = _ at he
    change SpatialC1BoundAt (spatialTestJet (fun x => f x*g x) 3) z (8*A*B)
    rw [he]
    exact hsecond' 1 1 3
  · have he := spatialDirectionalPartial_twice_mul (1,0) (0,1) f g hf hg
    change spatialTestJet (fun x => f x*g x) 4 = _ at he
    change SpatialC1BoundAt (spatialTestJet (fun x => f x*g x) 4) z (8*A*B)
    rw [he]
    exact hsecond' 1 2 4
  · have he := spatialDirectionalPartial_twice_mul (0,1) (0,1) f g hf hg
    change spatialTestJet (fun x => f x*g x) 5 = _ at he
    change SpatialC1BoundAt (spatialTestJet (fun x => f x*g x) 5) z (8*A*B)
    rw [he]
    exact hsecond' 2 2 5

theorem spatialSmoothCutoff_uniform_C3_bound (m : ℕ) :
    ∃A : ℝ, 0 ≤ A ∧ ∀j : Fin 6, ∀z : ℝ × ℝ,
      SpatialC1BoundAt (spatialTestJet (spatialSmoothCutoff m) j) z A := by
  have hs (j : Fin 6) := spatialTestJet_smooth _ (spatialSmoothCutoff_smooth m) j
  have hc (j : Fin 6) := spatialTestJet_compact _ (spatialSmoothCutoff_compact m) j
  have hv (j : Fin 6) := (hs j).continuous.bounded_above_of_compact_support (hc j)
  have hd (j : Fin 6) :=
    (show ContDiff ℝ ∞ (fderiv ℝ (spatialTestJet (spatialSmoothCutoff m) j)) from
      (hs j).fderiv_right (by simp)).continuous.bounded_above_of_compact_support
      ((hc j).fderiv ℝ)
  choose V hV using hv
  choose D hD using hd
  let A := ∑j : Fin 6, (|V j|+|D j|)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ => by positivity)
  have hh (j : Fin 6) : |V j|+|D j| ≤ A := by
    exact Finset.single_le_sum (f := fun k : Fin 6 => |V k|+|D k|)
      (fun k _ => by positivity) (Finset.mem_univ j)
  refine ⟨A, hA, ?_⟩
  intro j z
  refine ⟨(hs j).differentiable (by simp) z, ?_, ?_⟩
  · exact (hV j z).trans ((le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hh j)))
  · exact (hD j z).trans ((le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hh j)))

/-- A real compact cutoff globalizes the C3 budget; outside its support
both the actual jets and their derivatives vanish by locality. No
derivative of a discontinuous zero extension is taken. -/
theorem spatialSmoothCutoff_product_uniform_C3_budget (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃K : ℝ, 0 ≤ K ∧ ∀f : ℝ × ℝ → ℝ, ContDiff ℝ 3 f →
      (∀j : Fin 6, ∀z ∈ tsupport (spatialSmoothCutoff m),
        ‖spatialTestJet f j z‖ ≤ B ∧ ‖fderiv ℝ (spatialTestJet f j) z‖ ≤ B) →
      ∀j : Fin 6, ∀z : ℝ × ℝ,
        SpatialC1BoundAt (spatialTestJet (fun y => spatialSmoothCutoff m y*f y) j) z K := by
  obtain ⟨A, hA, ha⟩ := spatialSmoothCutoff_uniform_C3_bound m
  refine ⟨8*A*B, by positivity, ?_⟩
  intro f hf hb j z
  by_cases hz : z ∈ tsupport (spatialSmoothCutoff m)
  · apply spatialTestJet_product_C1_bound _ f
      ((spatialSmoothCutoff_smooth m).of_le (by simp)) (hf.of_le (by norm_num)) z A B
      (fun k => ha k z) _ j
    intro k
    exact ⟨(spatialTestJet_contDiff_one_of_contDiff_three f hf k).differentiable (by norm_num) z,
      (hb k z hz).1, (hb k z hz).2⟩
  · have hsub : tsupport (spatialTestJet (fun y => spatialSmoothCutoff m y*f y) j) ⊆
        tsupport (spatialSmoothCutoff m) :=
      (spatialTestJet_tsupport_subset _ j).trans tsupport_mul_subset_left
    have hzj : z ∉ tsupport (spatialTestJet (fun y => spatialSmoothCutoff m y*f y) j) :=
      fun h => hz (hsub h)
    refine ⟨(spatialTestJet_contDiff_one_of_contDiff_three _
      (((spatialSmoothCutoff_smooth m).of_le (by simp)).mul hf) j).differentiable (by norm_num) z, ?_, ?_⟩
    · rw [image_eq_zero_of_notMem_tsupport hzj, norm_zero]
      positivity
    · rw [fderiv_of_notMem_tsupport ℝ hzj, norm_zero]
      positivity

end
end LSV
