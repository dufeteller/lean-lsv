import LSV.CommonMomentState
import Mathlib.Topology.MetricSpace.Cauchy

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A one-sided interval of prescribed positive length stays inside [0,T]
and within that distance of any given point, including either endpoint. -/
theorem exists_near_time_interval (T δ x : ℝ) (hδ : 0 < δ) (hδT : 2*δ ≤ T)
    (hx : x ∈ Icc 0 T) :
    ∃ a b : ℝ, a ≤ b ∧ b-a=δ ∧ Icc a b ⊆ Icc 0 T ∧
      ∀ y ∈ Icc a b, |y-x| ≤ δ := by
  by_cases hr : x+δ ≤ T
  · refine ⟨x,x+δ,by linarith,by ring,?_,?_⟩
    · intro y hy
      exact ⟨hx.1.trans hy.1,hy.2.trans hr⟩
    · intro y hy
      rw [abs_of_nonneg (by linarith [hy.1] : 0 ≤ y-x)]
      linarith [hy.2]
  · refine ⟨x-δ,x,by linarith,by ring,?_,?_⟩
    · intro y hy
      refine ⟨?_,hy.2.trans hx.2⟩
      linarith [not_le.mp hr,hy.1]
    · intro y hy
      rw [abs_of_nonpos (by linarith [hy.2] : y-x ≤ 0)]
      linarith [hy.1]

/-- L1 Cauchy plus POINTWISE asymptotic equicontinuity implies uniform
Cauchy on the closed interval. Continuity of the approximants is not assumed.
The proof controls boundary points by intervals of positive Lebesgue length. -/
theorem uniformCauchyOn_of_L1_cauchy_and_time_modulus (T : ℝ) (hT : 0 < T)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Integrable (f n) (compactTimeMeasure T))
    (hL1 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      (∫ t, |f n t-f m t| ∂compactTimeMeasure T) < ε)
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u v : ℝ, u ∈ Icc 0 T → v ∈ Icc 0 T → |v-u| ≤ δ → |f n v-f n u| ≤ ε) :
    UniformCauchySeqOn f atTop (Icc 0 T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨δ0,hδ0,hM⟩ := hmod (ε/4) (by positivity)
  let δ := min δ0 (T/2)
  have hδ : 0 < δ := lt_min hδ0 (half_pos hT)
  have hδ0' : δ ≤ δ0 := min_le_left _ _
  have hδT : 2*δ ≤ T := by have hh := min_le_right δ0 (T/2); dsimp [δ] at *; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp hM
  obtain ⟨K,hK⟩ := hL1 (δ*ε/4) (by positivity)
  refine ⟨max N K,?_⟩
  intro n hn m hm x hx
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hmN : N ≤ m := le_trans (le_max_left _ _) hm
  have hnK : K ≤ n := le_trans (le_max_right _ _) hn
  have hmK : K ≤ m := le_trans (le_max_right _ _) hm
  have hsmall := hK n hnK m hmK
  rw [Real.dist_eq]
  by_contra hbad
  have hlarge : ε ≤ |f n x-f m x| := le_of_not_gt hbad
  obtain ⟨a,b,hab,hlen,hsub,hnear⟩ := exists_near_time_interval T δ x hδ hδT hx
  have hd : Integrable (fun t => |f n t-f m t|) (compactTimeMeasure T) := ((hf n).sub (hf m)).abs
  have hμ : volume.restrict (Icc a b) ≤ compactTimeMeasure T := Measure.restrict_mono hsub (le_refl _)
  have hdi : Integrable (fun t => |f n t-f m t|) (volume.restrict (Icc a b)) := hd.mono_measure hμ
  have hlower (y : ℝ) (hy : y ∈ Icc a b) : ε/2 ≤ |f n y-f m y| := by
    have hny := hN n hnN x y hx (hsub hy) ((hnear y hy).trans hδ0')
    have hmy := hN m hmN x y hx (hsub hy) ((hnear y hy).trans hδ0')
    have h1 := abs_sub_le (f n x) (f n y) (f m x)
    have h2 := abs_sub_le (f n y) (f m y) (f m x)
    rw [abs_sub_comm (f n x) (f n y)] at h1
    linarith
  have hlow := integral_mono_ae (μ := volume.restrict (Icc a b))
    (integrable_const (ε/2)) hdi
    ((ae_restrict_mem measurableSet_Icc).mono (fun y hy => hlower y hy))
  have hconst : (∫ _t in Icc a b, ε/2)=δ*(ε/2) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const]
    simp only [smul_eq_mul,hlen]
  rw [hconst] at hlow
  have hupp := integral_mono_measure hμ (ae_of_all _ (fun t => abs_nonneg (f n t-f m t))) hd
  have hcontr := hlow.trans hupp
  nlinarith
end
end LSV
