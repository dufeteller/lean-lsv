import LSV.WeightedProducts
import LSV.SupermartingaleConstantExpectation
import Mathlib.Probability.Process.LocalProperty

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fatou with the actual localizing sequence proves the supermartingale
property. Integrability at the deterministic times can, in the LSV
application, be supplied by the already calibrated law curve. No uniform
integrability of the stopped family is assumed. -/
theorem nonnegative_local_martingale_supermartingale
    {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ι (inferInstance:MeasurableSpace Ω))
    (X : ι→Ω→ℝ) (hXa : StronglyAdapted ℱ X)
    (hXi : ∀t,Integrable (X t) μ) (hX0 : ∀t ω,0≤X t ω)
    (hX : Locally (fun Z=>Martingale Z ℱ μ) ℱ X μ) :
    Supermartingale X ℱ μ := by
  let τ:=hX.localSeq
  let Y:=fun n=>stoppedProcess (fun t=>{ω | ⊥<τ n ω}.indicator (X t)) (τ n)
  have hY (n : ℕ) : Martingale (Y n) ℱ μ:=hX.stoppedProcess_localSeq n
  have hYn (n : ℕ) (t : ι) (ω : Ω) : 0≤Y n t ω := by
    dsimp [Y,stoppedProcess]
    exact Set.indicator_nonneg (fun _ _=>hX0 _ _) _
  have hYe (n : ℕ) (t : ι) (ω : Ω) (ht : (t:WithTop ι)<τ n ω) : Y n t ω=X t ω := by
    dsimp only [Y]
    rw [stoppedProcess_eq_of_le ht.le]
    apply Set.indicator_of_mem
    exact lt_of_le_of_lt (show (⊥:WithTop ι)≤(t:WithTop ι) from bot_le) ht
  have hset (s t : ι) (hst : s≤t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      (∫ω in A,X t ω ∂μ)≤∫ω in A,X s ω ∂μ := by
    let E:=fun n=>A∩{ω | (s:WithTop ι)<τ n ω}
    have hE (n : ℕ) : MeasurableSet[ℱ s] (E n) := by
      apply hA.inter
      simpa only [Set.compl_setOf,not_le] using
        (hX.isLocalizingSequence_localSeq.isStoppingTime n |>.measurableSet_le s).compl
    have hEm (n : ℕ) : MeasurableSet (E n):=ℱ.le s _ (hE n)
    have hAm : MeasurableSet A:=ℱ.le s _ hA
    let fn:=fun n=>(E n).indicator (Y n t)
    have hfi (n : ℕ) : Integrable (fn n) μ:=(hY n).integrable t |>.indicator (hEm n)
    have hfn (n : ℕ) : ∀ω,0≤fn n ω:=Set.indicator_nonneg (fun ω _=>hYn n t ω)
    have hfb (n : ℕ) : (∫ω,fn n ω ∂μ)≤∫ω in A,X s ω ∂μ := by
      rw [integral_indicator (hEm n)]
      have he: (∫ω in E n,Y n t ω ∂μ)=(∫ω in E n,Y n s ω ∂μ):=
        ((hY n).setIntegral_eq hst (hE n)).symm
      rw [he]
      have heq : (∫ω in E n,Y n s ω ∂μ)=(∫ω in E n,X s ω ∂μ):=by
        apply setIntegral_congr_fun (hEm n)
        intro ω hω
        exact hYe n s ω hω.2
      rw [heq]
      exact setIntegral_mono_set (hXi s).integrableOn (ae_of_all _ (hX0 s)) (Eventually.of_forall (fun _ h=>h.1))
    have hlim : ∀ᵐω∂μ,Tendsto (fun n=>fn n ω) atTop (𝓝 (A.indicator (X t) ω)) := by
      filter_upwards [hX.isLocalizingSequence_localSeq.tendsto_top] with ω hω
      apply tendsto_const_nhds.congr'
      have he:=hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))
      filter_upwards [he] with n hn
      have hsτ:(s:WithTop ι)<τ n ω:=lt_of_le_of_lt (WithTop.coe_le_coe.mpr hst) hn
      by_cases hωA:ω∈A
      · simp only [fn,E,Set.indicator_of_mem hωA,
          Set.indicator_of_mem (show ω∈A∩{ω | (s:WithTop ι)<τ n ω} from ⟨hωA,hsτ⟩)]
        exact (hYe n t ω hn).symm
      · have hnE:ω∉E n:=fun h=>hωA h.1
        simp only [fn,Set.indicator_of_notMem hnE,Set.indicator_of_notMem hωA]
    have hf:=nonnegative_fatou_bound fn (A.indicator (X t)) (∫ω in A,X s ω ∂μ)
      hfi ((hXi t).indicator hAm).aestronglyMeasurable
      (fun n=>ae_of_all _ (hfn n))
      (ae_of_all _ (Set.indicator_nonneg (fun ω _=>hX0 t ω))) hfb hlim
    simpa only [integral_indicator hAm] using hf.2
  have hneg:Submartingale (-X) ℱ μ:=submartingale_of_setIntegral_le hXa.neg
    (fun t=>(hXi t).neg) (fun s t hst A hA=>by
      simpa only [Pi.neg_apply,integral_neg,neg_le_neg_iff] using hset s t hst A hA)
  simpa only [neg_neg] using hneg.neg

/-- A nonnegative local martingale with the calibrated constant first
moment is a true martingale, with no Novikov or higher-moment premise. -/
theorem nonnegative_local_martingale_of_constant_expectation
    {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ι (inferInstance:MeasurableSpace Ω))
    (X : ι→Ω→ℝ) (hXa : StronglyAdapted ℱ X)
    (hXi : ∀t,Integrable (X t) μ) (hX0 : ∀t ω,0≤X t ω)
    (hX : Locally (fun Z=>Martingale Z ℱ μ) ℱ X μ)
    (hc : ∀s t,s≤t→(∫ω,X t ω ∂μ)=(∫ω,X s ω ∂μ)) :
    Martingale X ℱ μ :=
  supermartingale_martingale_of_constant_expectation μ ℱ X
    (nonnegative_local_martingale_supermartingale μ ℱ X hXa hXi hX0 hX) hc

end
end LSV
