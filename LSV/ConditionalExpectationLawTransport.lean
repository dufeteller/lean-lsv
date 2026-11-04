import LSV.CompletedConditionalExpectation

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Transfer a conditional mean from the joint law to any random pair
with that law. The conditioning sigma-algebra is exactly that generated
by the first coordinate on the new probability space. -/
theorem conditionalExpectation_of_pair_law
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] (κ : Measure (X×Y)) [IsFiniteMeasure κ]
    (Z : Ω→X×Y) (hZ : Measurable Z) (hLaw : μ.map Z=κ)
    (V : X×Y→ℝ) (M : X→ℝ) (hVm : Measurable V) (hMm : Measurable M)
    (hVi : Integrable V κ) (hMi : Integrable (fun z : X×Y=>M z.1) κ)
    (he : (fun z : X×Y=>M z.1)=ᵐ[κ]
      κ[V|MeasurableSpace.comap (Prod.fst : X×Y→X) inferInstance]) :
    (fun ω=>M (Z ω).1)=ᵐ[μ]
      μ[fun ω=>V (Z ω)|MeasurableSpace.comap (fun ω=>(Z ω).1) inferInstance] := by
  have hVm' : AEStronglyMeasurable V (μ.map Z):=hVm.aestronglyMeasurable
  have hMm' : AEStronglyMeasurable (fun z : X×Y=>M z.1) (μ.map Z):=
    (hMm.comp measurable_fst).aestronglyMeasurable
  have hVi' : Integrable (fun ω=>V (Z ω)) μ := by
    apply (integrable_map_measure hVm' hZ.aemeasurable).mp
    rwa [hLaw]
  have hMi' : Integrable (fun ω=>M (Z ω).1) μ := by
    apply (integrable_map_measure hMm' hZ.aemeasurable).mp
    rwa [hLaw]
  apply ae_eq_condExp_of_forall_setIntegral_eq (measurable_fst.comp hZ).comap_le hVi'
    (fun _ _ _=>hMi'.integrableOn) _ _
  · intro A hA _
    obtain ⟨S,hS,rfl⟩:=MeasurableSpace.measurableSet_comap.mp hA
    have hpre : MeasurableSet ((Prod.fst : X×Y→X) ⁻¹' S):=hS.preimage measurable_fst
    have hcset : MeasurableSet[MeasurableSpace.comap (Prod.fst : X×Y→X) inferInstance]
        ((Prod.fst : X×Y→X) ⁻¹' S):=⟨S,hS,rfl⟩
    calc
      (∫ω in (fun ω=>(Z ω).1) ⁻¹' S,M (Z ω).1 ∂μ)=
          ∫z in (Prod.fst : X×Y→X) ⁻¹' S,M z.1 ∂μ.map Z :=
        (setIntegral_map hpre hMm' hZ.aemeasurable).symm
      _ = ∫z in (Prod.fst : X×Y→X) ⁻¹' S,V z ∂κ := by
        rw [hLaw]
        rw [setIntegral_congr_ae hpre (he.mono (fun _ h _=>h)),
          setIntegral_condExp (measurable_fst : Measurable (Prod.fst : X×Y→X)).comap_le hVi hcset]
      _ = ∫ω in (fun ω=>(Z ω).1) ⁻¹' S,V (Z ω) ∂μ := by
        rw [←hLaw]
        exact setIntegral_map hpre hVm' hZ.aemeasurable
  · exact (hMm.comp (comap_measurable (fun ω=>(Z ω).1))).stronglyMeasurable.aestronglyMeasurable

end
end LSV
