import LSV.WeakEntropyLimit
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace LSV
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Scaling the quadratic dual bound gives the exact norm bound on the
 distributional functional. No derivative of the density is assumed. -/
theorem quadratic_bound_linear (S : Submodule ℝ H) (l : S →ₗ[ℝ] ℝ)
    (B : ℝ) (hQ : ∀ u : S, 2*l u-‖(u : H)‖^2 ≤ B) :
    0 ≤ B ∧ ∀ u : S, ‖l u‖ ≤ Real.sqrt B * ‖u‖ := by
  have hB : 0 ≤ B := by simpa using hQ 0
  refine ⟨hB, fun u => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hn2 : ‖u‖^2 ≠ 0 := ne_of_gt (sq_pos_of_pos hn)
  have hh := hQ ((l u / ‖u‖^2) • u)
  simp only [map_smul, smul_eq_mul, Submodule.coe_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, div_pow] at hh
  change 2*(l u / ‖u‖^2 * l u) - (l u)^2 / (‖u‖^2)^2 * ‖u‖^2 ≤ B at hh
  have he : 2*(l u / ‖u‖^2 * l u) - (l u)^2 / (‖u‖^2)^2 * ‖u‖^2 =
      (l u)^2 / ‖u‖^2 := by
    field_simp
    <;> norm_num
  rw [he] at hh
  have hs := (div_le_iff₀ (sq_pos_of_pos hn)).mp hh
  have hr := Real.sq_sqrt hB
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (l u), Real.sqrt_nonneg B, abs_nonneg (l u),
    mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg u)]

/-- Riesz representation from the quadratic bound; the test subspace may be
nonclosed. No weak derivative, density of tests, or lower weight bound is assumed. -/
theorem quadratic_bound_representation [CompleteSpace H]
    (S : Submodule ℝ H) (l : S →ₗ[ℝ] ℝ) (B : ℝ)
    (hQ : ∀ u : S, 2*l u-‖(u : H)‖^2 ≤ B) :
    ∃ g : H, (∀ u : S, ⟪g, (u : H)⟫ = l u) ∧ ‖g‖^2 ≤ B := by
  obtain ⟨hB, hb⟩ := quadratic_bound_linear S l B hQ
  let f : S →L[ℝ] ℝ := l.mkContinuous (Real.sqrt B) hb
  obtain ⟨F, hF, hnorm⟩ := exists_extension_norm_eq S f
  let g : H := (InnerProductSpace.toDual ℝ H).symm F
  have hg : ‖g‖ ≤ Real.sqrt B := by
    calc
      ‖g‖ = ‖F‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map F
      _ = ‖f‖ := hnorm
      _ ≤ Real.sqrt B := l.mkContinuous_norm_le (Real.sqrt_nonneg B) hb
  refine ⟨g, fun u => ?_, ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply, hF u]
    rfl
  · nlinarith [Real.sq_sqrt hB, norm_nonneg g, Real.sqrt_nonneg B]

/-- Completing the square bounds every dual test by a representing energy. -/
theorem represented_quadratic_le (g u : H) :
    2*⟪g,u⟫-‖u‖^2 ≤ ‖g‖^2 := by
  have h := norm_sub_sq_real g u
  nlinarith [sq_nonneg ‖g-u‖]

/-- Exact identification with the minimum energy of a representing weak
 derivative. Boundedness excludes the meaningless real supremum of an
 unbounded set. The representing field is constructed, not assumed. -/
theorem weak_dissipation_identification [CompleteSpace H]
    (S : Submodule ℝ H) (l : S →ₗ[ℝ] ℝ)
    (hb : BddAbove (Set.range (fun u : S => 2*l u-‖(u : H)‖^2))) :
    ∃ g : H, (∀ u : S, ⟪g, (u : H)⟫ = l u) ∧
      ‖g‖^2 = sSup (Set.range (fun u : S => 2*l u-‖(u : H)‖^2)) ∧
      ∀ h : H, (∀ u : S, ⟪h, (u : H)⟫ = l u) → ‖g‖^2 ≤ ‖h‖^2 := by
  let Q := fun u : S => 2*l u-‖(u : H)‖^2
  obtain ⟨g, hg, he⟩ := quadratic_bound_representation S l (sSup (Set.range Q))
    (fun u => le_csSup hb (Set.mem_range_self u))
  have hl (h : H) (hh : ∀ u : S, ⟪h,(u : H)⟫ = l u) :
      sSup (Set.range Q) ≤ ‖h‖^2 := by
    apply csSup_le (Set.range_nonempty Q)
    rintro _ ⟨u,rfl⟩
    dsimp [Q]
    rw [← hh u]
    exact represented_quadratic_le h u
  exact ⟨g, hg, le_antisymm he (hl g hg), fun h hh => he.trans (hl h hh)⟩

/-- Density is needed only for uniqueness, not for existence of the field. -/
theorem weak_representative_unique (S : Submodule ℝ H)
    (hd : Dense (S : Set H)) (g h : H)
    (he : ∀ u : S, ⟪g,(u : H)⟫ = ⟪h,(u : H)⟫) : g = h := by
  have hall : ∀ u : H, ⟪g,u⟫ = ⟪h,u⟫ := by
    have hc : IsClosed {u : H | ⟪g,u⟫ = ⟪h,u⟫} :=
      isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    have hs : (S : Set H) ⊆ {u : H | ⟪g,u⟫ = ⟪h,u⟫} := fun u hu => he ⟨u,hu⟩
    exact fun u => (closure_minimal hs hc) (hd u)
  have hz : ‖g-h‖^2 = 0 := by
    have hh := hall (g-h)
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, hh, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
/-- Version for genuine test functions mapped to a weighted Hilbert space.
Null weighted tests are quotiented out internally using the quadratic bound. -/
theorem mapped_weak_dissipation_identification [CompleteSpace H]
    {T : Type*} [AddCommGroup T] [Module ℝ T]
    (j : T →ₗ[ℝ] H) (l : T →ₗ[ℝ] ℝ)
    (hb : BddAbove (Set.range (fun t : T => 2*l t-‖j t‖^2))) :
    ∃ g : H, (∀ t : T, ⟪g,j t⟫ = l t) ∧
      ‖g‖^2 = sSup (Set.range (fun t : T => 2*l t-‖j t‖^2)) := by
  obtain ⟨B,hB⟩ := hb
  have hB0 : 0 ≤ B := by simpa using hB (Set.mem_range_self (0 : T))
  have hnorm (t : T) : ‖l t‖ ≤ Real.sqrt B * ‖j t‖ := by
    by_cases hz : j t = 0
    · have hh := hB (Set.mem_range_self (((B+1)/(2*l t)) • t))
      by_cases hl : l t = 0
      · simp [hl, hz]
      have he : 2 * ((B+1)/(2*l t)*l t) = B+1 := by
        field_simp [hl]
        <;> ring
      simp only [map_smul, smul_eq_mul, hz, smul_zero, norm_zero, zero_pow,
        sub_zero] at hh
      rw [he] at hh
      linarith
    · have hn : 0 < ‖j t‖ := norm_pos_iff.mpr hz
      have hh := hB (Set.mem_range_self ((l t/‖j t‖^2) • t))
      simp only [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, div_pow] at hh
      have he : 2*(l t/‖j t‖^2*l t)-(l t)^2/(‖j t‖^2)^2*‖j t‖^2 =
          (l t)^2/‖j t‖^2 := by
        field_simp
        <;> norm_num
      rw [he] at hh
      have hs := (div_le_iff₀ (sq_pos_of_pos hn)).mp hh
      rw [Real.norm_eq_abs]
      nlinarith [Real.sq_sqrt hB0, sq_abs (l t), Real.sqrt_nonneg B,
        abs_nonneg (l t), mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg (j t))]
  let lr : j.range →L[ℝ] ℝ := l.compLeftInverse j
  have he (t : T) : lr ⟨j t, LinearMap.mem_range_self j t⟩ = l t :=
    l.compLeftInverse_apply_of_bdd j ⟨Real.sqrt B, hnorm⟩ t (j t) rfl
  have hQr : Set.range (fun u : j.range => 2*lr u-‖(u : H)‖^2) =
      Set.range (fun t : T => 2*l t-‖j t‖^2) := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨t,ht⟩ := u.property
      have hu : u = ⟨j t,LinearMap.mem_range_self j t⟩ := Subtype.ext ht.symm
      simp only [hu, he]
      exact Set.mem_range_self t
    · rintro ⟨t,rfl⟩
      exact ⟨⟨j t,LinearMap.mem_range_self j t⟩, by simp only [he]⟩
  obtain ⟨g,hg,henergy,-⟩ := weak_dissipation_identification j.range lr.toLinearMap
    (by simpa only [ContinuousLinearMap.coe_coe, hQr] using (show BddAbove (Set.range (fun t : T => 2*l t-‖j t‖^2)) from ⟨B,hB⟩))
  refine ⟨g, fun t => ?_, ?_⟩
  · exact (hg ⟨j t,LinearMap.mem_range_self j t⟩).trans (he t)
  · simpa only [ContinuousLinearMap.coe_coe, hQr] using henergy

end
end LSV
