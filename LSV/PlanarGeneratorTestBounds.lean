import LSV.PlanarGenerator
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace LSV
noncomputable section

/-- A smooth compact test supplies common global bounds and Lipschitz
constants for all five true first and second differential jets. -/
theorem compact_spatialDifferentialJet_bounds_lipschitz
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃B : ℝ,0≤B ∧ ∃L : ℝ≥0,∀i : Fin 5,
      (∀z,‖spatialDifferentialJet φ i z‖≤B) ∧
      LipschitzWith L (spatialDifferentialJet φ i) := by
  classical
  have hs (i : Fin 5) : ContDiff ℝ ∞ (spatialDifferentialJet φ i) :=
    spatialTestJet_smooth φ hφ i.succ
  have hcompact (i : Fin 5) : HasCompactSupport (spatialDifferentialJet φ i) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (spatialDifferentialJet_tsupport_subset φ i)
  have he (i : Fin 5) : ∃B : ℝ,0≤B ∧ ∃L : ℝ≥0,
      (∀z,‖spatialDifferentialJet φ i z‖≤B) ∧
      LipschitzWith L (spatialDifferentialJet φ i) := by
    obtain ⟨B,hB⟩:=(hs i).continuous.bounded_above_of_compact_support (hcompact i)
    obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport (hcompact i) (hs i) (by simp)
    exact ⟨|B|,abs_nonneg _,L,fun z=>(hB z).trans (le_abs_self B),hL⟩
  choose B hB L hb hL using he
  refine ⟨∑i,B i,Finset.sum_nonneg (fun i _=>hB i),∑i,L i,?_⟩
  intro i
  have hLi : LipschitzWith (L i) (spatialDifferentialJet φ i):=hL i
  refine ⟨fun z=>(hb i z).trans ?_,hLi.weaken ?_⟩
  · exact Finset.single_le_sum (fun j _=>hB j) (Finset.mem_univ i)
  · exact Finset.single_le_sum (fun j _=>(show 0≤L j from zero_le)) (Finset.mem_univ i)

private theorem scalar_half_bounds_lipschitz (f : ℝ×ℝ→ℝ)
    (K : ℝ) (hK : 0≤K) (L : ℝ≥0) (hb : ∀z,‖f z‖≤K)
    (hL : LipschitzWith L f) :
    (∀z,‖f z/2‖≤K) ∧ LipschitzWith L (fun z=>f z/2) := by
  constructor
  · intro z
    rw [norm_div]
    norm_num
    have hz:=hb z
    rw [Real.norm_eq_abs] at hz
    linarith
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh:=hL.dist_le_mul x y
    simp only [Real.dist_eq] at hh ⊢
    rw [←sub_div,abs_div]
    norm_num
    linarith [mul_nonneg L.coe_nonneg (dist_nonneg (x:=x) (y:=y))]

namespace PlanarCoefficientField

/-- Dividing the two diagonal covariance entries by two preserves common
bounds and spatial Lipschitz constants for the five generator coefficients. -/
theorem generatorVector_bounds_lipschitz (d : PlanarCoefficientField)
    (t K : ℝ) (hK : 0≤K) (L : ℝ≥0)
    (hbd : ∀i z,‖d.drift i (t,z)‖≤K)
    (hLd : ∀i,LipschitzWith L (fun z=>d.drift i (t,z)))
    (hbc : ∀i z,‖d.covariance i (t,z)‖≤K)
    (hLc : ∀i,LipschitzWith L (fun z=>d.covariance i (t,z))) :
    ∀i : Fin 5,(∀z,‖d.generatorVector i (t,z)‖≤K) ∧
      LipschitzWith L (fun z=>d.generatorVector i (t,z)) := by
  intro i
  fin_cases i
  · exact ⟨hbd 0,hLd 0⟩
  · exact ⟨hbd 1,hLd 1⟩
  · exact scalar_half_bounds_lipschitz _ K hK L (hbc 0) (hLc 0)
  · exact ⟨hbc 1,hLc 1⟩
  · exact scalar_half_bounds_lipschitz _ K hK L (hbc 2) (hLc 2)

/-- The actual Borel generator of a smooth compact test is globally bounded
and spatially Lipschitz on one common full-measure set of times. All test
derivative budgets are derived from smoothness and compact support. -/
theorem generator_compact_test_bounds_lipschitz (d : PlanarCoefficientField)
    (K : ℝ) (hK : 0≤K) (L₀ : ℝ≥0)
    (hbd : ∀ᵐt∂volume,∀i z,‖d.drift i (t,z)‖≤K)
    (hLd : ∀ᵐt∂volume,∀i,LipschitzWith L₀ (fun z=>d.drift i (t,z)))
    (hbc : ∀ᵐt∂volume,∀i z,‖d.covariance i (t,z)‖≤K)
    (hLc : ∀ᵐt∂volume,∀i,LipschitzWith L₀ (fun z=>d.covariance i (t,z)))
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃B : ℝ,0≤B ∧ ∃L : ℝ≥0,∀ᵐt∂volume,
      (∀z,‖d.generator φ (t,z)‖≤B) ∧
      LipschitzWith L (fun z=>d.generator φ (t,z)) := by
  classical
  obtain ⟨M,hM,J,hj⟩:=compact_spatialDifferentialJet_bounds_lipschitz φ hφ hc
  let A : ℝ := (J:ℝ)*K+M*(L₀:ℝ)
  have hA : 0≤A:=by dsimp [A]; positivity
  refine ⟨5*M*K,by positivity,(5*A).toNNReal,?_⟩
  filter_upwards [hbd,hLd,hbc,hLc] with t hbd hLd hbc hLc
  have hv:=d.generatorVector_bounds_lipschitz t K hK L₀ hbd hLd hbc hLc
  constructor
  · intro z
    change ‖∑i : Fin 5,spatialDifferentialJet φ i z*d.generatorVector i (t,z)‖≤_
    calc
      _≤∑i : Fin 5,‖spatialDifferentialJet φ i z*d.generatorVector i (t,z)‖ :=
        norm_sum_le _ _
      _≤∑_i : Fin 5,M*K := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul ((hj i).1 z) ((hv i).1 z) (norm_nonneg _) hM
      _=5*M*K := by simp; ring
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hi (i : Fin 5) :
        ‖spatialDifferentialJet φ i x*d.generatorVector i (t,x)-
          spatialDifferentialJet φ i y*d.generatorVector i (t,y)‖≤A*dist x y := by
      have hx:=((hj i).2).dist_le_mul x y
      have hy:=((hv i).2).dist_le_mul x y
      simp only [Real.dist_eq] at hx hy
      have he : spatialDifferentialJet φ i x*d.generatorVector i (t,x)-
          spatialDifferentialJet φ i y*d.generatorVector i (t,y)=
          (spatialDifferentialJet φ i x-spatialDifferentialJet φ i y)*d.generatorVector i (t,x)+
          spatialDifferentialJet φ i y*(d.generatorVector i (t,x)-d.generatorVector i (t,y)) := by ring
      rw [he]
      calc
        _≤‖(spatialDifferentialJet φ i x-spatialDifferentialJet φ i y)*d.generatorVector i (t,x)‖+
          ‖spatialDifferentialJet φ i y*(d.generatorVector i (t,x)-d.generatorVector i (t,y))‖ := norm_add_le _ _
        _≤((J:ℝ)*dist x y)*K+M*((L₀:ℝ)*dist x y) := by
          rw [norm_mul,norm_mul]
          apply add_le_add
          · exact mul_le_mul hx ((hv i).1 x) (norm_nonneg _) (by positivity)
          · exact mul_le_mul ((hj i).1 y) hy (norm_nonneg _) hM
        _=A*dist x y := by dsimp [A]; ring
    rw [Real.dist_eq]
    change ‖(∑i : Fin 5,spatialDifferentialJet φ i x*d.generatorVector i (t,x))-
      (∑i : Fin 5,spatialDifferentialJet φ i y*d.generatorVector i (t,y))‖≤_
    rw [←Finset.sum_sub_distrib]
    calc
      _≤∑i : Fin 5,‖spatialDifferentialJet φ i x*d.generatorVector i (t,x)-
        spatialDifferentialJet φ i y*d.generatorVector i (t,y)‖ := norm_sum_le _ _
      _≤∑_i : Fin 5,A*dist x y:=Finset.sum_le_sum (fun i _=>hi i)
      _=((5*A).toNNReal:ℝ)*dist x y := by
        rw [Real.coe_toNNReal (5*A) (by positivity)]
        simp
        ring

end PlanarCoefficientField
end
end LSV
