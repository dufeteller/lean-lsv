import LSV.ScalarDrivenEuler

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- Adaptedness of an elementary integral requires no martingale law.
Before a coefficient is measurable, its segment is identically zero. -/
theorem elementaryMartingaleProcess_stronglyAdapted {Ω ι : Type*}
    [MeasurableSpace Ω] [LinearOrder ι]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : StronglyAdapted ℱ M)
    (τ : ℕ → ι) (hτ : Monotone τ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k,StronglyMeasurable[ℱ (τ k)] (H k)) (N : ℕ) :
    StronglyAdapted ℱ (elementaryMartingaleProcess M τ H N) := by
  intro t
  have hm : StronglyMeasurable[ℱ t] (∑ k ∈ Finset.range N,
      elementaryMartingaleSegment M (τ k) (τ (k+1)) (H k) t) := by
    apply Finset.stronglyMeasurable_sum
    intro k hk
    by_cases hkt : τ k≤t
    · exact ((hH k).mono (ℱ.mono hkt)).mul
        (((hM _).mono (ℱ.mono (min_le_left _ _))).sub
          ((hM _).mono (ℱ.mono (min_le_left _ _))))
    · have htk := le_of_not_ge hkt
      have he : elementaryMartingaleSegment M (τ k) (τ (k+1)) (H k) t=(fun _ => 0) := by
        funext ω
        simp only [elementaryMartingaleSegment,min_eq_left htk,
          min_eq_left (htk.trans (hτ (Nat.le_succ k))),sub_self,mul_zero]
      rw [he]
      exact stronglyMeasurable_const
  have he : (∑ k ∈ Finset.range N,
      elementaryMartingaleSegment M (τ k) (τ (k+1)) (H k) t)=
      elementaryMartingaleProcess M τ H N t := by
    funext ω
    simp only [Finset.sum_apply,elementaryMartingaleProcess]
  rw [he] at hm
  exact hm

namespace OriginalLSVCoefficientValues

theorem scalarDrivenEulerProcess_stronglyAdapted (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ ⟨0,⟨le_rfl,hT.le⟩⟩] ξ)
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : StronglyAdapted ℱ W) :
    StronglyAdapted ℱ (d.scalarDrivenEulerProcess hT.le n ξ W) := by
  have ha := d.scalarDrivenEulerVariance_stronglyMeasurable hT n ℱ ξ hξ W hW
  have hd := elementaryMartingaleProcess_stronglyAdapted ℱ (fun t (_ : Ω) => t.1)
    (fun _ => stronglyMeasurable_const) (d.scalarNormalizationGrid hT.le n)
    (d.scalarNormalizationGrid_monotone hT n) _ ha (n+1)
  have hm := elementaryMartingaleProcess_stronglyAdapted ℱ W hW
    (d.scalarNormalizationGrid hT.le n) (d.scalarNormalizationGrid_monotone hT n)
    _ (fun k => (ha k).measurable.sqrt.stronglyMeasurable) (n+1)
  exact fun t => ((hξ.mono (ℱ.mono t.2.1)).sub ((hd t).measurable.div_const 2).stronglyMeasurable).add (hm t)

theorem scalarDrivenEulerState_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (ξ : Ω → ℝ) (hξ : Measurable ξ)
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : ∀ t,Measurable (W t)) :
    ∀ k,Measurable (d.scalarDrivenEulerState hT n ξ W k) := by
  intro k
  induction k with
  | zero => exact hξ
  | succ k ih =>
    have ha : Measurable (d.scalarDrivenEulerVariance hT n ξ W k) :=
      (d.scalarEulerVariance_measurable _ _).comp ih
    exact (ih.sub ((ha.const_mul _).div_const 2)).add (ha.sqrt.mul ((hW _).sub (hW _)))

theorem scalarDrivenEulerProcess_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (ξ : Ω → ℝ) (hξ : Measurable ξ)
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : ∀ t,Measurable (W t))
    (t : Icc (0:ℝ) d.T) : Measurable (d.scalarDrivenEulerProcess hT n ξ W t) := by
  have ha (k) : Measurable (d.scalarDrivenEulerVariance hT n ξ W k) :=
    (d.scalarEulerVariance_measurable _ _).comp (d.scalarDrivenEulerState_measurable hT n ξ hξ W hW k)
  unfold scalarDrivenEulerProcess elementaryMartingaleProcess elementaryMartingaleSegment
  exact (hξ.sub ((Finset.measurable_sum _ (fun k _ => (ha k).mul measurable_const)).div_const 2)).add
    (Finset.measurable_sum _ (fun k _ => (ha k).sqrt.mul ((hW _).sub (hW _))))

/-- An explicit Borel map from the initial value and a continuous noise
path to the interpolated Euler path. No probability measure is selected. -/
def scalarDrivenEulerPath (d : OriginalLSVCoefficientValues) (hT : 0≤d.T) (n : ℕ)
    (p : ℝ × C(Icc (0:ℝ) d.T,ℝ)) : C(Icc (0:ℝ) d.T,ℝ) :=
  ⟨fun t => d.scalarDrivenEulerProcess hT n (fun _ : Unit => p.1) (fun s _ => p.2 s) t (),
    d.scalarDrivenEulerProcess_continuous hT n _ _ (fun _ => p.2.continuous) ()⟩

/-- Substitution commutes with the finite recursion. -/
theorem scalarDrivenEulerState_comp (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω Ω' : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ)
    (f : Ω' → Ω) (k : ℕ) (ω : Ω') :
    d.scalarDrivenEulerState hT n (ξ ∘ f) (fun t => W t ∘ f) k ω=
      d.scalarDrivenEulerState hT n ξ W k (f ω) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [scalarDrivenEulerState,ih,Function.comp_apply]

theorem scalarDrivenEulerPath_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T) (n : ℕ) :
    Measurable (d.scalarDrivenEulerPath hT n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have he : (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarDrivenEulerPath hT n p t)=
      d.scalarDrivenEulerProcess hT n Prod.fst (fun s (p : ℝ × C(Icc (0:ℝ) d.T,ℝ)) => p.2 s) t := by
    funext p
    simp only [scalarDrivenEulerPath,ContinuousMap.coe_mk,scalarDrivenEulerProcess,
      elementaryMartingaleProcess,elementaryMartingaleSegment,scalarDrivenEulerVariance,
      scalarDrivenEulerDiffusion]
    have hc (k) : d.scalarDrivenEulerState hT n (fun _ : Unit => p.1) (fun s _ => p.2 s) k ()=
        d.scalarDrivenEulerState hT n Prod.fst (fun s (p : ℝ × C(Icc (0:ℝ) d.T,ℝ)) => p.2 s) k p :=
      d.scalarDrivenEulerState_comp hT n Prod.fst (fun s (p : ℝ × C(Icc (0:ℝ) d.T,ℝ)) => p.2 s) (fun _ : Unit => p) k ()
    simp_rw [hc]
  rw [he]
  exact d.scalarDrivenEulerProcess_measurable hT n _ measurable_fst _
    (fun s => (ContinuousMap.measurable_eval s).comp measurable_snd) t

theorem scalarDrivenEulerState_past (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ)
    (k : ℕ) (ω ω' : Ω) (hξ : ξ ω=ξ ω')
    (hW : ∀ s≤d.scalarNormalizationGrid hT.le n k,W s ω=W s ω') :
    d.scalarDrivenEulerState hT.le n ξ W k ω=d.scalarDrivenEulerState hT.le n ξ W k ω' := by
  induction k with
  | zero => exact hξ
  | succ k ih =>
    have hk := d.scalarNormalizationGrid_monotone hT n (Nat.le_succ k)
    have he := ih (fun s hs => hW s (hs.trans hk))
    simp only [scalarDrivenEulerState,he,hW _ le_rfl,hW _ hk]

theorem scalarDrivenEulerProcess_past (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ)
    (t : Icc (0:ℝ) d.T) (ω ω' : Ω) (hξ : ξ ω=ξ ω')
    (hW : ∀ s≤t,W s ω=W s ω') :
    d.scalarDrivenEulerProcess hT.le n ξ W t ω=d.scalarDrivenEulerProcess hT.le n ξ W t ω' := by
  have hv (k) (hk : d.scalarNormalizationGrid hT.le n k≤t) :
      d.scalarDrivenEulerVariance hT.le n ξ W k ω=d.scalarDrivenEulerVariance hT.le n ξ W k ω' := by
    unfold scalarDrivenEulerVariance
    rw [d.scalarDrivenEulerState_past hT n ξ W k ω ω' hξ (fun s hs => hW s (hs.trans hk))]
  have hseg (k) :
      elementaryMartingaleSegment W (d.scalarNormalizationGrid hT.le n k)
        (d.scalarNormalizationGrid hT.le n (k+1)) (d.scalarDrivenEulerDiffusion hT.le n ξ W k) t ω=
      elementaryMartingaleSegment W (d.scalarNormalizationGrid hT.le n k)
        (d.scalarNormalizationGrid hT.le n (k+1)) (d.scalarDrivenEulerDiffusion hT.le n ξ W k) t ω' := by
    by_cases hk : d.scalarNormalizationGrid hT.le n k≤t
    · simp only [elementaryMartingaleSegment,scalarDrivenEulerDiffusion,hv k hk,hW _ (min_le_left _ _)]
    · have ht := le_of_not_ge hk
      simp only [elementaryMartingaleSegment,min_eq_left ht,
        min_eq_left (ht.trans (d.scalarNormalizationGrid_monotone hT n (Nat.le_succ k))),sub_self,mul_zero]
  have hclock (k) :
      elementaryMartingaleSegment (fun s (_ : Ω) => s.1) (d.scalarNormalizationGrid hT.le n k)
        (d.scalarNormalizationGrid hT.le n (k+1)) (d.scalarDrivenEulerVariance hT.le n ξ W k) t ω=
      elementaryMartingaleSegment (fun s (_ : Ω) => s.1) (d.scalarNormalizationGrid hT.le n k)
        (d.scalarNormalizationGrid hT.le n (k+1)) (d.scalarDrivenEulerVariance hT.le n ξ W k) t ω' := by
    by_cases hk : d.scalarNormalizationGrid hT.le n k≤t
    · simp only [elementaryMartingaleSegment,hv k hk]
    · have ht := le_of_not_ge hk
      simp only [elementaryMartingaleSegment,min_eq_left ht,
        min_eq_left (ht.trans (d.scalarNormalizationGrid_monotone hT n (Nat.le_succ k))),sub_self,mul_zero]
  simp only [scalarDrivenEulerProcess,elementaryMartingaleProcess,hξ,hseg,hclock]

end OriginalLSVCoefficientValues
end
end LSV
