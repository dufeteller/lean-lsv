import LSV.KilledLawMassExhaustion

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- The living marginal of a possibly killed random variable. Only the
survival event is retained, so its total mass is the survival probability. -/
def killedLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω→ℝ×ℝ) (alive : Set Ω) : Measure (ℝ×ℝ) :=
  (P.restrict alive).map X

theorem killedLaw_mass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω→ℝ×ℝ) (hX : Measurable X) (alive : Set Ω) :
    (killedLaw P X alive).real univ=P.real alive := by
  rw [killedLaw,map_measureReal_apply hX MeasurableSet.univ]
  simp only [preimage_univ,measureReal_restrict_apply_univ]

/-- Exhaustion of the actual living masses implies almost-sure survival
in at least one localization domain. The events need not even be nested. -/
theorem killed_law_exhaustion_survival_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (X : ℕ→Ω→ℝ×ℝ) (hX : ∀n,Measurable (X n))
    (alive : ℕ→Set Ω) (ha : ∀n,MeasurableSet (alive n))
    (hm : Tendsto (fun n=>1-(killedLaw (P:Measure Ω) (X n) (alive n)).real univ)
      atTop (𝓝 0)) :
    ∀ᵐ sample ∂(P:Measure Ω), ∃n,sample∈alive n := by
  have ht : Tendsto (fun n=>1-(P:Measure Ω).real (alive n)) atTop (𝓝 0):=by
    simpa only [killedLaw_mass _ _ (hX _)] using hm
  let U:Set Ω:=⋃n,alive n
  have hU : MeasurableSet U:=MeasurableSet.iUnion ha
  have hmass : (P:Measure Ω).real U=1:=by
    have hupper : (P:Measure Ω).real U≤1:=by
      simpa only [probReal_univ] using
        (measureReal_mono (μ:=(P:Measure Ω)) (subset_univ U))
    have hlow : 1-(P:Measure Ω).real U≤0:=
      le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun n=>by
        have hh:=measureReal_mono (μ:=(P:Measure Ω)) (subset_iUnion alive n)
        linarith)
    linarith
  have hprob : (P:Measure Ω) U=1:=by
    exact (ENNReal.toReal_eq_one_iff _).mp hmass
  have hae : U∈ae (P:Measure Ω):=(mem_ae_iff_prob_eq_one hU).mpr hprob
  change ∀ᵐ sample ∂(P:Measure Ω),sample∈U at hae
  exact hae.mono (fun sample hs=>mem_iUnion.mp hs)

/-- A non-explosion implication for genuinely killed marginals. The
bounded-domain comparison and Dynkin identities remain explicit inputs;
no survival probability, desired marginal equality, or initial moment is
assumed. The conclusion also identifies all bounded measurable test limits. -/
theorem dominated_killed_process_survival_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (X : ℕ→Ω→ℝ×ℝ) (hX : ∀n,Measurable (X n))
    (alive : ℕ→Set Ω) (ha : ∀n,MeasurableSet (alive n))
    (μ₀ q : ProbabilityMeasure (ℝ×ℝ))
    (hdom : ∀n,killedLaw (P:Measure Ω) (X n) (alive n)≤(q:Measure (ℝ×ℝ)))
    (μ : Measure (ℝ×(ℝ×ℝ))) (η : ℕ→Measure (ℝ×(ℝ×ℝ))) (hη : ∀n,η n≤μ)
    (c : Fin 5→ℝ×(ℝ×ℝ)→ℝ) (hc : ∀i,Integrable (c i) μ)
    (hDynkin : ∀n,(∫z,spatialSmoothCutoff n z ∂killedLaw (P:Measure Ω) (X n) (alive n))=
      (∫z,spatialSmoothCutoff n z ∂(μ₀:Measure (ℝ×ℝ)))+
        ∫w,spatialLinearGenerator c (spatialSmoothCutoff n) w ∂η n) :
    (∀ᵐ sample ∂(P:Measure Ω), ∃n,sample∈alive n) ∧
    ∀ (f : ℝ×ℝ→ℝ),Measurable f→(∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
      Tendsto (fun n=>∫z,f z ∂killedLaw (P:Measure Ω) (X n) (alive n))
        atTop (𝓝 (∫z,f z ∂(q:Measure (ℝ×ℝ)))) := by
  have hh:=killed_laws_exhaust_dominated_probability μ₀ q
    (fun n=>killedLaw (P:Measure Ω) (X n) (alive n)) hdom μ η hη c hc hDynkin
  exact ⟨killed_law_exhaustion_survival_ae P X hX alive ha hh.1,hh.2⟩

end
end LSV
