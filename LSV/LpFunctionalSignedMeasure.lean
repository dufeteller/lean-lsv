import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.InfiniteSum.Module

open MeasureTheory Set Filter
open scoped Topology ENNReal symmDiff Function
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- Indicators as Lq elements, with the vector-measure convention on
nonmeasurable sets. Only a finite local reference measure is needed. -/
def lpSetIndicator (s : Set Ω) : Lp ℝ q μ := by
  classical
  exact if hs : MeasurableSet s then indicatorConstLp q hs (measure_ne_top μ s) (1:ℝ) else 0

@[simp] theorem lpSetIndicator_empty : lpSetIndicator μ q ∅ = 0 := by
  simp [lpSetIndicator]

theorem lpSetIndicator_measurable (s : Set Ω) (hs : MeasurableSet s) :
    lpSetIndicator μ q s = indicatorConstLp q hs (measure_ne_top μ s) (1:ℝ) := by
  simp [lpSetIndicator,hs]

theorem lpSetIndicator_disjoint_union (s t : Set Ω) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hd : Disjoint s t) :
    lpSetIndicator μ q (s∪t)=lpSetIndicator μ q s+lpSetIndicator μ q t := by
  simp only [lpSetIndicator_measurable μ q _ (hs.union ht),
    lpSetIndicator_measurable μ q _ hs,lpSetIndicator_measurable μ q _ ht]
  exact indicatorConstLp_disjoint_union hs ht (measure_ne_top μ s) (measure_ne_top μ t) hd 1

/-- Countable additivity in Lq is proved from continuity of finite-measure
sets, for every finite q. In particular it is not an Lq reflexivity premise. -/
theorem lpSetIndicator_hasSum (hq : q ≠ ∞) (s : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet (s n)) (hd : Pairwise (Disjoint on s)) :
    HasSum (fun n => lpSetIndicator μ q (s n)) (lpSetIndicator μ q (⋃ n,s n)) := by
  classical
  let U := ⋃ n,s n
  let V := fun J : Finset ℕ => ⋃ n∈J,s n
  have hU : MeasurableSet U := MeasurableSet.iUnion hs
  have hV (J : Finset ℕ) : MeasurableSet (V J) := J.measurableSet_biUnion (fun n _ => hs n)
  have hsub (J : Finset ℕ) : V J ⊆ U := by
    intro z hz
    simp only [V,mem_iUnion,exists_prop] at hz
    rcases hz with ⟨n,_,hz⟩
    exact mem_iUnion.mpr ⟨n,hz⟩
  have hmono : Monotone V := by
    intro J K hJK z hz
    simp only [V,mem_iUnion,exists_prop] at hz ⊢
    rcases hz with ⟨n,hn,hz⟩
    exact ⟨n,hJK hn,hz⟩
  have hempty : (⋂ J : Finset ℕ,U\V J) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzU := (mem_iInter.mp hz ∅).1
    rcases mem_iUnion.mp hzU with ⟨n,hn⟩
    have hzV := (mem_iInter.mp hz {n}).2
    exact hzV (by simp [V,hn])
  have htail : Tendsto (fun J : Finset ℕ => μ (U\V J)) atTop (𝓝 0) := by
    have hh := tendsto_measure_iInter_atTop (μ:=μ)
      (fun J => (hU.diff (hV J)).nullMeasurableSet)
      (show Antitone (fun J : Finset ℕ => U\V J) from fun J K hJK => sdiff_subset_sdiff_right (hmono hJK))
      ⟨∅,measure_ne_top μ _⟩
    simpa only [hempty,measure_empty,Function.comp_def] using hh
  have hsymm : Tendsto (fun J : Finset ℕ => μ (V J ∆ U)) atTop (𝓝 0) := by
    convert htail using 1
    ext J
    congr 1
    ext z
    have hz := hsub J (a:=z)
    simp only [Set.mem_symmDiff,Set.mem_sdiff]
    tauto
  have hl := tendsto_indicatorConstLp_set (μ:=μ) (p:=q) (s:=U) (hs:=hU)
    (hμs:=measure_ne_top μ U) (t:=V) (ht:=hV) (hμt:=fun J=>measure_ne_top μ (V J)) (c:=(1:ℝ)) hq hsymm
  have hsum (J : Finset ℕ) : lpSetIndicator μ q (V J)=∑ n∈J,lpSetIndicator μ q (s n) := by
    induction J using Finset.induction_on with
    | empty => simp [V]
    | @insert n J hn hJ =>
      have he : V (insert n J)=s n∪V J := by simp [V]
      rw [he,lpSetIndicator_disjoint_union μ q _ _ (hs n) (hV J),hJ,Finset.sum_insert hn]
      simp only [V,disjoint_iUnion_right]
      intro i hi
      exact hd (by intro he; subst i; exact hn hi)
  change Tendsto (fun J : Finset ℕ => ∑ n∈J,lpSetIndicator μ q (s n)) atTop
    (𝓝 (lpSetIndicator μ q U))
  simpa only [←hsum,lpSetIndicator_measurable μ q _ hU,
    lpSetIndicator_measurable μ q _ (hV _)] using hl

/-- A continuous functional on Lq produces a countably additive signed
measure, without assuming a representing density. -/
def lpFunctionalSignedMeasure (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ) : SignedMeasure Ω where
  measureOf' s := Λ (lpSetIndicator μ q s)
  empty' := by simp
  not_measurable' s hs := by simp [lpSetIndicator,hs]
  m_iUnion' s hs hd := (lpSetIndicator_hasSum μ q hq s hs hd).map Λ.toAddMonoidHom Λ.continuous

theorem lpFunctionalSignedMeasure_apply (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ)
    (s : Set Ω) (hs : MeasurableSet s) :
    lpFunctionalSignedMeasure μ q hq Λ s = Λ (indicatorConstLp q hs (measure_ne_top μ s) (1:ℝ)) := by
  change Λ (lpSetIndicator μ q s)=_
  rw [lpSetIndicator_measurable μ q s hs]

/-- Absolute continuity is inherited from the Lq equivalence relation. -/
theorem lpFunctionalSignedMeasure_absolutelyContinuous (hq : q ≠ ∞)
    (Λ : Lp ℝ q μ →L[ℝ] ℝ) :
    lpFunctionalSignedMeasure μ q hq Λ ≪ᵥ μ.toENNRealVectorMeasure := by
  apply VectorMeasure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hz
  rw [lpFunctionalSignedMeasure_apply μ q hq Λ s hs]
  have he : indicatorConstLp q hs (measure_ne_top μ s) (1:ℝ) = 0 := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p:=q) (hs:=hs) (hμs:=measure_ne_top μ s) (c:=(1:ℝ)),
      compl_mem_ae_iff.mpr hz,Lp.coeFn_zero ℝ q μ] with z he hn hz0
    simp only [he,indicator_of_notMem hn,hz0,Pi.zero_apply]
  rw [he,map_zero]

/-- Radon--Nikodym already constructs an integrable candidate from the
functional. The subsequent Lr norm bound and representation on all Lq tests
are separate results, not asserted by this first construction block. -/
theorem lpFunctional_exists_integrable_density (hq : q ≠ ∞)
    (Λ : Lp ℝ q μ →L[ℝ] ℝ) :
    ∃ D : Ω → ℝ, Integrable D μ ∧
      ∀ (s : Set Ω) (hs : MeasurableSet s), (∫ z in s,D z ∂μ)=
        Λ (indicatorConstLp q hs (measure_ne_top μ s) (1:ℝ)) := by
  let m:=lpFunctionalSignedMeasure μ q hq Λ
  refine ⟨m.rnDeriv μ,m.integrable_rnDeriv μ,?_⟩
  intro s hs
  have h := congrArg (fun v : SignedMeasure Ω=>v s)
    (m.withDensityᵥ_rnDeriv_eq μ (lpFunctionalSignedMeasure_absolutelyContinuous μ q hq Λ))
  rw [withDensityᵥ_apply (m.integrable_rnDeriv μ) hs] at h
  exact h.trans (lpFunctionalSignedMeasure_apply μ q hq Λ s hs)

end
end LSV
