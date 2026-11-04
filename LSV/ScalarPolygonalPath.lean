import LSV.ScalarEulerChain
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.CompactOpen

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A continuous ramp on the unit grid, constant before and after its cell. -/
def scalarGridRamp (k : ℕ) (u : ℝ) : ℝ := min 1 (max 0 (u-k))

theorem scalarGridRamp_continuous (k : ℕ) : Continuous (scalarGridRamp k) := by
  unfold scalarGridRamp
  fun_prop

theorem scalarGridRamp_bounds (k : ℕ) (u : ℝ) :
    0≤scalarGridRamp k u ∧ scalarGridRamp k u≤1 := by
  unfold scalarGridRamp
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem scalarGridRamp_monotone (k : ℕ) : Monotone (scalarGridRamp k) := by
  intro s t hst
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hst _))

theorem scalarGridRamp_at_nat (k n : ℕ) :
    scalarGridRamp k n=if k<n then 1 else 0 := by
  unfold scalarGridRamp
  split_ifs with h
  · have hn : (k:ℝ)+1≤n := by exact_mod_cast h
    rw [max_eq_right (by linarith),min_eq_left (by linarith)]
  · have hn : (n:ℝ)≤k := by exact_mod_cast Nat.le_of_not_gt h
    rw [max_eq_left (by linarith),min_eq_right (by norm_num)]

theorem scalarGridRamp_sum (N : ℕ) (u : ℝ) :
    ∑ k∈Finset.range N,scalarGridRamp k u=min (N:ℝ) (max 0 u) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [scalarGridRamp,Nat.cast_add,Nat.cast_one]
    rcases le_total u 0 with hu|hu
    · have hN : (0:ℝ)≤N := Nat.cast_nonneg N
      rw [max_eq_left hu,max_eq_left (by linarith)]
      simp [hN,show (0:ℝ)≤(N:ℝ)+1 by positivity]
    · rw [max_eq_right hu]
      rcases le_total u (N:ℝ) with hN|hN
      · rw [min_eq_right hN,max_eq_left (by linarith),min_eq_right (by norm_num),
          min_eq_right (by linarith)]
        ring
      · rw [min_eq_left hN,max_eq_right (by linarith)]
        rcases le_total u ((N:ℝ)+1) with hNu|hNu
        · rw [min_eq_right (by linarith),min_eq_right hNu]; ring
        · rw [min_eq_left (by linarith),min_eq_left hNu]

/-- Polygonal interpolation of the first N increments, constant outside its grid. -/
def scalarPolygonal (N : ℕ) (h : ℝ) (z : ℕ → ℝ) (t : ℝ) : ℝ :=
  z 0+∑ k∈Finset.range N,scalarGridRamp k (t/h)*(z (k+1)-z k)

theorem scalarPolygonal_joint_continuous (N : ℕ) (h : ℝ) :
    Continuous (fun zt : (ℕ → ℝ) × ℝ=>scalarPolygonal N h zt.1 zt.2) := by
  unfold scalarPolygonal scalarGridRamp
  fun_prop

theorem scalarPolygonal_grid (N n : ℕ) (hn : n≤N) (h : ℝ) (hh : h≠0)
    (z : ℕ → ℝ) : scalarPolygonal N h z ((n:ℝ)*h)=z n := by
  unfold scalarPolygonal
  rw [mul_div_cancel_right₀ _ hh]
  simp_rw [scalarGridRamp_at_nat,ite_mul,one_mul,zero_mul]
  have he : (∑ k∈Finset.range N,if k<n then z (k+1)-z k else 0)=
      ∑ k∈Finset.range n,(z (k+1)-z k) := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [he,Finset.sum_range_sub]
  ring

theorem scalarPolygonal_sub (N : ℕ) (h : ℝ) (z : ℕ → ℝ) (s t : ℝ) :
    scalarPolygonal N h z t-scalarPolygonal N h z s=
      ∑ k∈Finset.range N,(scalarGridRamp k (t/h)-scalarGridRamp k (s/h))*(z (k+1)-z k) := by
  unfold scalarPolygonal
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The weights of a time increment are nonnegative and have total mass (t-s)/h. -/
theorem scalarPolygonal_weights (N : ℕ) (h : ℝ) (hh : 0<h)
    (s t : ℝ) (hs : 0≤s) (hst : s≤t) (ht : t≤(N:ℝ)*h) :
    (∀ k,0≤scalarGridRamp k (t/h)-scalarGridRamp k (s/h) ∧
      scalarGridRamp k (t/h)-scalarGridRamp k (s/h)≤1) ∧
    (∑ k∈Finset.range N,(scalarGridRamp k (t/h)-scalarGridRamp k (s/h)))=(t-s)/h ∧
    h*(∑ k∈Finset.range N,(scalarGridRamp k (t/h)-scalarGridRamp k (s/h))^2)≤t-s := by
  have hs' : 0≤s/h := div_nonneg hs hh.le
  have ht' : 0≤t/h := div_nonneg (hs.trans hst) hh.le
  have hst' : s/h≤t/h := div_le_div_of_nonneg_right hst hh.le
  have htN : t/h≤N := (div_le_iff₀ hh).mpr ht
  have hw (k : ℕ) : 0≤scalarGridRamp k (t/h)-scalarGridRamp k (s/h) ∧
      scalarGridRamp k (t/h)-scalarGridRamp k (s/h)≤1 :=
    ⟨sub_nonneg.mpr (scalarGridRamp_monotone k hst'),by
      linarith [(scalarGridRamp_bounds k (t/h)).2,(scalarGridRamp_bounds k (s/h)).1]⟩
  have he : (∑ k∈Finset.range N,(scalarGridRamp k (t/h)-scalarGridRamp k (s/h)))=(t-s)/h := by
    rw [Finset.sum_sub_distrib,scalarGridRamp_sum,scalarGridRamp_sum,
      max_eq_right ht',max_eq_right hs',min_eq_right htN,min_eq_right (hst'.trans htN)]
    ring
  refine ⟨hw,he,?_⟩
  calc h*(∑ k∈Finset.range N,(scalarGridRamp k (t/h)-scalarGridRamp k (s/h))^2)
      ≤h*(∑ k∈Finset.range N,(scalarGridRamp k (t/h)-scalarGridRamp k (s/h))) := by
        apply mul_le_mul_of_nonneg_left _ hh.le
        exact Finset.sum_le_sum (fun k _=>by nlinarith [(hw k).1,(hw k).2])
    _ = t-s := by rw [he]; field_simp

/-- A measurable map into the actual continuous-path space, with its Borel sigma algebra. -/
def scalarPolygonalPath (T : ℝ) (N : ℕ) (h : ℝ) (z : ℕ → ℝ) : C(Icc (0:ℝ) T,ℝ) :=
  ⟨fun t=>scalarPolygonal N h z t,
    (scalarPolygonal_joint_continuous N h).comp (continuous_const.prodMk continuous_subtype_val)⟩

theorem scalarPolygonalPath_measurable (T : ℝ) (N : ℕ) (h : ℝ) :
    Measurable (scalarPolygonalPath T N h) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((scalarPolygonal_joint_continuous N h).comp
    (continuous_id.prodMk continuous_const)).measurable

namespace OriginalLSVCoefficientValues

/-- A concrete probability on C([0,T],R), pushed forward from the existing Euler law.
This is a finite-mesh approximation, not yet a limiting diffusion. -/
def scalarEulerContinuousLaw (d : OriginalLSVCoefficientValues) (N : ℕ) (h : ℝ)
    (μ₀ : ProbabilityMeasure ℝ) : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ) :=
  (d.scalarEulerTrajectoryLaw h μ₀).map (scalarPolygonalPath d.T N h)

theorem scalarEulerContinuousLaw_grid (d : OriginalLSVCoefficientValues)
    (N n : ℕ) (hn : n≤N) (h : ℝ) (hh : h≠0) (μ₀ : ProbabilityMeasure ℝ)
    (ht : (n:ℝ)*h∈Icc (0:ℝ) d.T) :
    (d.scalarEulerContinuousLaw N h μ₀).map (fun z=>z ⟨(n:ℝ)*h,ht⟩)=
      d.scalarEulerLaw h μ₀ n := by
  apply Subtype.ext
  change ((d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)).map
    (scalarPolygonalPath d.T N h)).map (fun z=>z ⟨(n:ℝ)*h,ht⟩)=_
  rw [Measure.map_map (ContinuousMap.measurable_eval _) (scalarPolygonalPath_measurable _ _ _)]
  congr 1
  funext z
  exact scalarPolygonal_grid N n hn h hh z

theorem scalarEulerContinuousLaw_initial (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (N : ℕ) (h : ℝ) (hh : h≠0) (μ₀ : ProbabilityMeasure ℝ) :
    (d.scalarEulerContinuousLaw N h μ₀).map (fun z=>z ⟨0,⟨le_rfl,hT⟩⟩)=μ₀ := by
  simpa only [Nat.cast_zero,zero_mul,d.scalarEulerLaw_zero] using
    d.scalarEulerContinuousLaw_grid N 0 (Nat.zero_le _) h hh μ₀ (by simpa using hT)

end OriginalLSVCoefficientValues
end
end LSV
