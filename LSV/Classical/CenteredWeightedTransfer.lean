import LSV.Classical.CenteredOccupationDensity

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Exact transfer of an unbounded weighted density from the rectangular
occupation measure to physical centred coordinates. Integrability is proved
by translation and zero extension, not by a bounded-weight assumption. -/
theorem centered_weighted_integrability_and_integral (L : S.StrongDensityLimit)
    (U : ℝ×(ℝ×ℝ)→ℝ)
    (hi : Integrable (fun w=>L.density w*
      U (w.1,w.2-(g.initial.Lx/2,g.initial.Ly/2))) S.occupationBase) :
    Integrable (fun w=>S.centeredDensity L w*U w)
      ((compactTimeMeasure g.T).prod (volume : Measure (ℝ×ℝ))) ∧
    (∫ w,S.centeredDensity L w*U w
      ∂((compactTimeMeasure g.T).prod (volume : Measure (ℝ×ℝ))))=
    ∫ w,L.density w*U (w.1,w.2-(g.initial.Lx/2,g.initial.Ly/2)) ∂S.occupationBase := by
  let c : ℝ×ℝ:=(g.initial.Lx/2,g.initial.Ly/2)
  let C : Set (ℝ×(ℝ×ℝ)):=univ ×ˢ (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly)
  let μ:=(compactTimeMeasure g.T).prod (volume : Measure (ℝ×ℝ))
  let f : ℝ×(ℝ×ℝ)→ℝ:=fun w=>L.density w*U (w.1,w.2-c)
  have hC : MeasurableSet C:=MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hb : μ.restrict C=S.occupationBase := by
    dsimp only [μ,C,occupationBase]
    rw [←Measure.prod_restrict,Measure.restrict_univ]
    congr 1
    exact (Measure.prod_restrict _ _).symm
  have hif : Integrable f (μ.restrict C):=hb.symm ▸ hi
  have hiI : Integrable (C.indicator f) μ := (integrable_indicator_iff hC).mpr hif
  have hmp : MeasurePreserving (fun w : ℝ×(ℝ×ℝ)=>(w.1,w.2+c)) μ μ :=
    (MeasurePreserving.id (compactTimeMeasure g.T)).prod (measurePreserving_add_right volume c)
  have hemb : MeasurableEmbedding (fun w : ℝ×(ℝ×ℝ)=>(w.1,w.2+c)) :=
    MeasurableEmbedding.id.prodMap (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have he : (fun w : ℝ×(ℝ×ℝ)=>C.indicator f (w.1,w.2+c))=
      (fun w=>S.centeredDensity L w*U w) := by
    funext w
    by_cases hz : w.2+c∈Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly
    · rw [indicator_of_mem (show (w.1,w.2+c)∈C from ⟨mem_univ _,hz⟩)]
      dsimp only [f]
      rw [add_sub_cancel_right]
      change L.density (w.1,w.2+c)*U w=
        ((Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
          (fun z=>L.density (w.1,z)) (w.2+c))*U w
      rw [indicator_of_mem hz]
    · rw [indicator_of_notMem (show (w.1,w.2+c)∉C from fun h=>hz h.2)]
      change 0=((Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
        (fun z=>L.density (w.1,z)) (w.2+c))*U w
      rw [indicator_of_notMem hz,zero_mul]
  constructor
  · have hh:=(hmp.integrable_comp_emb hemb).mpr hiI
    change Integrable (fun w : ℝ×(ℝ×ℝ)=>C.indicator f (w.1,w.2+c)) μ at hh
    rwa [he] at hh
  · have hh:=hmp.integral_comp hemb (C.indicator f)
    change (∫ w,C.indicator f (w.1,w.2+c) ∂μ)=_ at hh
    rw [he,integral_indicator hC,hb] at hh
    exact hh

end ClassicalSelectedFiniteDensitySequence
end
end LSV
