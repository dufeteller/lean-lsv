import LSV.Classical.CenteredOccupationDensity

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Centring and zero extension of an arbitrary space-time field. For a
derivative this is only a field: no derivative identity across the cell
boundary is asserted. Interior test identities are supplied separately. -/
def centeredSpaceTimeField (Lx Ly : ℝ) (f : ℝ×(ℝ×ℝ)→ℝ)
    (w : ℝ×(ℝ×ℝ)) : ℝ :=
  (Icc 0 Lx ×ˢ Icc 0 Ly).indicator (fun z=>f (w.1,z))
    (w.2+(Lx/2,Ly/2))

theorem centeredSpaceTimeField_measurable (Lx Ly : ℝ)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f) :
    Measurable (centeredSpaceTimeField Lx Ly f) := by
  let A : ℝ×(ℝ×ℝ)→ℝ×ℝ:=fun w=>w.2+(Lx/2,Ly/2)
  have hA : Measurable A:=measurable_snd.add_const _
  change Measurable ((A ⁻¹' (Icc 0 Lx ×ˢ Icc 0 Ly)).indicator
    (fun w=>f (w.1,A w)))
  exact (hf.comp (measurable_fst.prodMk hA)).indicator
    ((measurableSet_Icc.prod measurableSet_Icc).preimage hA)

/-- Exact change of coordinates for arbitrary integrable signed fields,
over any time measure. No bound on the density or on the field is used. -/
theorem centeredSpaceTimeField_integrable_and_integral
    (κ : Measure ℝ) [SFinite κ] (Lx Ly : ℝ) (f : ℝ×(ℝ×ℝ)→ℝ)
    (hf : Integrable f (κ.prod (rectangleMeasure Lx Ly))) :
    Integrable (centeredSpaceTimeField Lx Ly f)
      (κ.prod (volume : Measure (ℝ×ℝ))) ∧
    (∫ w,centeredSpaceTimeField Lx Ly f w ∂κ.prod volume)=
      ∫ w,f w ∂κ.prod (rectangleMeasure Lx Ly) := by
  let c : ℝ×ℝ:=(Lx/2,Ly/2)
  let C : Set (ℝ×(ℝ×ℝ)):=univ ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let μ:=κ.prod (volume : Measure (ℝ×ℝ))
  have hC : MeasurableSet C:=MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hbase : μ.restrict C=κ.prod (rectangleMeasure Lx Ly) := by
    dsimp only [μ,C]
    rw [←Measure.prod_restrict,Measure.restrict_univ]
    congr 1
    exact (Measure.prod_restrict _ _).symm
  have hif : Integrable f (μ.restrict C) := hbase.symm ▸ hf
  have hiI : Integrable (C.indicator f) μ :=
    (integrable_indicator_iff hC).mpr hif
  have hmp : MeasurePreserving (fun w : ℝ×(ℝ×ℝ)=>(w.1,w.2+c)) μ μ:=
    (MeasurePreserving.id κ).prod (measurePreserving_add_right volume c)
  have hemb : MeasurableEmbedding (fun w : ℝ×(ℝ×ℝ)=>(w.1,w.2+c)):=
    MeasurableEmbedding.id.prodMap (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have he : (fun w : ℝ×(ℝ×ℝ)=>C.indicator f (w.1,w.2+c))=
      centeredSpaceTimeField Lx Ly f := by
    funext w
    by_cases hz : w.2+c∈Icc 0 Lx ×ˢ Icc 0 Ly
    · rw [indicator_of_mem (show (w.1,w.2+c)∈C from ⟨mem_univ _,hz⟩)]
      exact (indicator_of_mem hz (fun z=>f (w.1,z))).symm
    · rw [indicator_of_notMem (show (w.1,w.2+c)∉C from fun h=>hz h.2)]
      exact (indicator_of_notMem hz (fun z=>f (w.1,z))).symm
  constructor
  · have hh:=(hmp.integrable_comp_emb hemb).mpr hiI
    change Integrable (fun w : ℝ×(ℝ×ℝ)=>C.indicator f (w.1,w.2+c)) μ at hh
    rwa [he] at hh
  · have hh:=hmp.integral_comp hemb (C.indicator f)
    change (∫ w,C.indicator f (w.1,w.2+c) ∂μ)=_ at hh
    rw [he,integral_indicator hC,hbase] at hh
    exact hh

/-- Nonnegative fields remain nonnegative almost everywhere after centring.
The assertion includes the whole exterior of the cell. -/
theorem centeredSpaceTimeField_nonnegative (κ : Measure ℝ) [SFinite κ] (Lx Ly : ℝ)
    (f : ℝ×(ℝ×ℝ)→ℝ)
    (hf : ∀ᵐ w ∂κ.prod (rectangleMeasure Lx Ly),0≤f w) :
    ∀ᵐ w ∂κ.prod (volume : Measure (ℝ×ℝ)),0≤centeredSpaceTimeField Lx Ly f w := by
  let c : ℝ×ℝ:=(Lx/2,Ly/2)
  let C : Set (ℝ×(ℝ×ℝ)):=univ ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let μ:=κ.prod (volume : Measure (ℝ×ℝ))
  have hC : MeasurableSet C:=MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hbase : μ.restrict C=κ.prod (rectangleMeasure Lx Ly) := by
    dsimp only [μ,C]
    rw [←Measure.prod_restrict,Measure.restrict_univ]
    congr 1
    exact (Measure.prod_restrict _ _).symm
  have hi : ∀ᵐ w ∂μ,0≤C.indicator f w := by
    have hp : ∀ᵐ w ∂μ.restrict C,0≤f w:=hbase.symm ▸ hf
    filter_upwards [(ae_restrict_iff' hC).mp hp] with w hw
    by_cases hc : w∈C
    · simpa only [indicator_of_mem hc] using hw hc
    · simp only [indicator_of_notMem hc,le_refl]
  have hmp : MeasurePreserving (fun w : ℝ×(ℝ×ℝ)=>(w.1,w.2+c)) μ μ:=
    (MeasurePreserving.id κ).prod (measurePreserving_add_right volume c)
  have hh:=hmp.quasiMeasurePreserving.ae hi
  filter_upwards [hh] with w hw
  change 0≤C.indicator f (w.1,w.2+c) at hw
  change 0≤(Icc 0 Lx ×ˢ Icc 0 Ly).indicator (fun z=>f (w.1,z)) (w.2+c)
  by_cases hz : w.2+c∈Icc 0 Lx ×ˢ Icc 0 Ly
  · rw [indicator_of_mem hz]
    simpa only [indicator_of_mem (show (w.1,w.2+c)∈C from ⟨mem_univ _,hz⟩)] using hw
  · simp only [indicator_of_notMem hz,le_refl]

/-- The zero extension commutes with a perspective energy. This algebraic
identity is valid on the exterior because 0/0 is zero. -/
theorem centeredSpaceTimeField_energy (Lx Ly : ℝ)
    (p D η : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) :
    (centeredSpaceTimeField Lx Ly D w)^2/
      (centeredSpaceTimeField Lx Ly p w/(η (w.1,w.2+(Lx/2,Ly/2)))^2)=
      centeredSpaceTimeField Lx Ly (fun u=>(η u)^2*(D u)^2/p u) w := by
  dsimp only [centeredSpaceTimeField]
  by_cases hz : w.2+(Lx/2,Ly/2)∈Icc 0 Lx ×ˢ Icc 0 Ly
  · simp only [indicator_of_mem hz]
    rw [div_div_eq_mul_div]
    ring
  · simp only [indicator_of_notMem hz,zero_pow (by norm_num : (2:ℕ)≠0),zero_div]

/-- Testing a centred field is exactly testing the original field with the
translated test. This also proves the necessary integrability. -/
theorem centeredSpaceTimeField_test_integral
    (κ : Measure ℝ) [SFinite κ] (Lx Ly : ℝ) (f φ : ℝ×(ℝ×ℝ)→ℝ)
    (hf : Integrable f (κ.prod (rectangleMeasure Lx Ly)))
    (hφ : Measurable φ) (C : ℝ) (hb : ∀ w,‖φ w‖≤C) :
    Integrable (fun w=>centeredSpaceTimeField Lx Ly f w*φ w) (κ.prod volume) ∧
    (∫ w,centeredSpaceTimeField Lx Ly f w*φ w ∂κ.prod volume)=
      ∫ w,f w*φ (w.1,w.2-(Lx/2,Ly/2)) ∂κ.prod (rectangleMeasure Lx Ly) := by
  let c : ℝ×ℝ:=(Lx/2,Ly/2)
  have hm : Measurable (fun w : ℝ×(ℝ×ℝ)=>φ (w.1,w.2-c)):=
    hφ.comp (measurable_fst.prodMk (measurable_snd.sub_const _))
  have hfi : Integrable (fun w=>f w*φ (w.1,w.2-c)) (κ.prod (rectangleMeasure Lx Ly)):=
    hf.mul_bdd hm.aestronglyMeasurable (ae_of_all _ (fun w=>hb _))
  have he : centeredSpaceTimeField Lx Ly (fun w=>f w*φ (w.1,w.2-c))=
      (fun w=>centeredSpaceTimeField Lx Ly f w*φ w) := by
    ext w
    change (Icc 0 Lx ×ˢ Icc 0 Ly).indicator
      (fun z=>f (w.1,z)*φ (w.1,z-c)) (w.2+c)=
      (Icc 0 Lx ×ˢ Icc 0 Ly).indicator (fun z=>f (w.1,z)) (w.2+c)*φ w
    by_cases hz : w.2+c∈Icc 0 Lx ×ˢ Icc 0 Ly
    · simp only [indicator_of_mem hz,add_sub_cancel_right]
    · simp only [indicator_of_notMem hz,zero_mul]
  obtain ⟨hi,hint⟩:=centeredSpaceTimeField_integrable_and_integral κ Lx Ly _ hfi
  rw [he] at hi hint
  exact ⟨hi,hint⟩

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem centeredDensity_eq_centeredSpaceTimeField (L : S.StrongDensityLimit) :
    S.centeredDensity L=centeredSpaceTimeField g.initial.Lx g.initial.Ly L.density := rfl

end ClassicalSelectedFiniteDensitySequence
end
end LSV
