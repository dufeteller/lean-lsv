import LSV.ElementaryIntegralFourthMoment

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Clipping a time interval gives the difference of two stopped increments. -/
theorem stopped_increment_difference {ι : Type*} [LinearOrder ι]
    (f : ι → ℝ) (s t v u : ι) (hst : s≤t) (hvu : v≤u) :
    (f (min t u)-f (min t v))-(f (min s u)-f (min s v))=
      f (max s (min t u))-f (max s (min t v)) := by
  by_cases hus : u≤s
  · simp only [min_eq_right hus,min_eq_right (hvu.trans hus),
      min_eq_right (hus.trans hst),min_eq_right ((hvu.trans hus).trans hst),
      max_eq_left hus,max_eq_left (hvu.trans hus),sub_self]
  · have hsu : s≤u := le_of_not_ge hus
    have hstu : s≤min t u := le_min hst hsu
    by_cases hvs : v≤s
    · simp only [min_eq_left hsu,min_eq_right hvs,min_eq_right (hvs.trans hst),
        max_eq_right hstu,max_eq_left hvs]
      ring
    · have hsv : s≤v := le_of_not_ge hvs
      simp only [min_eq_left hsu,min_eq_left hsv,max_eq_right hstu,
        max_eq_right (le_min hst hsv),sub_self,sub_zero]

/-- A process increment is an elementary predictable integral on the clipped
partition. Coefficients strictly beyond t are set to zero to retain adaptation. -/
theorem elementaryMartingaleProcess_increment {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H : ℕ → Ω → ℝ) (N : ℕ) (s t : ι) (hst : s≤t) (ω : Ω) :
    elementaryMartingaleProcess M τ H N t ω-elementaryMartingaleProcess M τ H N s ω=
    elementaryMartingaleIntegral M (fun k => max s (min t (τ k)))
      (fun k ω => if τ k≤t then H k ω else 0) N ω := by
  classical
  simp only [elementaryMartingaleProcess,elementaryMartingaleIntegral,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only [elementaryMartingaleSegment]
  rw [← mul_sub,stopped_increment_difference (fun u => M u ω) s t (τ k) (τ (k+1)) hst (hτ (Nat.le_succ k))]
  by_cases hkt : τ k≤t
  · simp only [if_pos hkt]
  · have htk : t≤τ k := le_of_not_ge hkt
    simp only [if_neg hkt,min_eq_left htk,min_eq_left (htk.trans (hτ (Nat.le_succ k))),
      sub_self,mul_zero,zero_mul]

/-- Fourth moments of every time increment of an elementary integral.
The endpoints s and t need not be partition nodes. -/
theorem elementaryMartingaleProcess_increment_fourth_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [LinearOrder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ) (hM2 : ∀ t,MemLp (M t) 2 μ)
    (u : ι → ℝ) (hu : Monotone u) (K : ℝ) (hK : 0≤K)
    (h4 : ∀ s t, s≤t → Integrable (fun ω => (M t ω-M s ω)^4) μ)
    (h4b : ∀ s t, s≤t → (∫ ω,(M t ω-M s ω)^4 ∂μ)≤K*(u t-u s)^2)
    (τ : ℕ → ι) (hτ : Monotone τ) (H : ℕ → Ω → ℝ)
    (ha : ∀ k, StronglyMeasurable[ℱ (τ k)] (H k))
    (C : ℝ) (hC : 0≤C) (hb : ∀ k ω, |H k ω|≤C) (N : ℕ)
    (s t : ι) (hst : s≤t) (hs : τ 0≤s) (ht : t≤τ N) :
    Integrable (fun ω => (elementaryMartingaleProcess M τ H N t ω-
      elementaryMartingaleProcess M τ H N s ω)^4) μ ∧
    (∫ ω,(elementaryMartingaleProcess M τ H N t ω-
      elementaryMartingaleProcess M τ H N s ω)^4 ∂μ)≤
      (4*C^2*Real.sqrt K*(u t-u s))^2 := by
  classical
  let σ := fun k => max s (min t (τ k))
  let G := fun k ω => if τ k≤t then H k ω else 0
  have hσ : Monotone σ := monotone_const.max (monotone_const.min hτ)
  have hGa (k : ℕ) : StronglyMeasurable[ℱ (σ k)] (G k) := by
    by_cases hk : τ k≤t
    · dsimp only [G]
      simp only [if_pos hk]
      apply (ha k).mono (ℱ.mono _)
      dsimp only [σ]
      rw [min_eq_right hk]
      exact le_max_right _ _
    · dsimp only [G]
      simp only [if_neg hk]
      exact stronglyMeasurable_const
  have hGb (k : ℕ) (ω : Ω) : |G k ω|≤C := by
    dsimp only [G]
    split_ifs
    · exact hb k ω
    · simpa only [abs_zero] using hC
  have he := elementaryMartingaleIntegral_fourth_moment μ ℱ M hM hM2 u hu K hK h4 h4b
    σ hσ G hGa C hC hGb N
  have hσ0 : σ 0=s := by simp only [σ,min_eq_right (hs.trans hst),max_eq_left hs]
  have hσN : σ N=t := by simp only [σ,min_eq_left ht,max_eq_right hst]
  rw [hσ0,hσN] at he
  simpa only [elementaryMartingaleProcess_increment M τ hτ H N s t hst,σ,G] using he

end
end LSV
