import LSV.Classical.TorusOccupationTransfer
import LSV.Classical.CenteredLawIdentification
import LSV.Classical.FactorScalarBudgetTransfer

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The actual weak density, translated to the physical centred cell and
extended by zero. No derivative across the boundary of the cell is claimed. -/
def centeredDensity (L : S.StrongDensityLimit) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
    (fun z=>L.density (w.1,z)) (w.2.1+g.initial.Lx/2,w.2.2+g.initial.Ly/2)

theorem centeredDensity_measurable (L : S.StrongDensityLimit) :
    Measurable (S.centeredDensity L) := by
  let A : ℝ×(ℝ×ℝ)→ℝ×ℝ:=fun w=>(w.2.1+g.initial.Lx/2,w.2.2+g.initial.Ly/2)
  have hA : Measurable A:=(measurable_snd.fst.add_const _).prodMk (measurable_snd.snd.add_const _)
  change Measurable ((A ⁻¹' (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly)).indicator
    (fun w : ℝ×(ℝ×ℝ)=>L.density (w.1,A w)))
  exact ((Lp.stronglyMeasurable L.density).measurable.comp
    (measurable_fst.prodMk hA)).indicator
    ((measurableSet_Icc.prod measurableSet_Icc).preimage hA)

theorem centeredDensity_translate (L : S.StrongDensityLimit) (t : ℝ) (z : ℝ×ℝ) :
    S.centeredDensity L (t,(z.1-g.initial.Lx/2,z.2-g.initial.Ly/2))=
      (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator (fun u=>L.density (t,u)) z := by
  unfold centeredDensity
  simp only [sub_add_cancel,Prod.mk.eta]

/-- Translation of each nonnegative density integral is exact. -/
theorem centeredDensity_lintegral (L : S.StrongDensityLimit) (t : ℝ)
    (U : ℝ×ℝ→ℝ≥0∞) (hU : Measurable U) :
    (∫⁻ z, ENNReal.ofReal (S.centeredDensity L (t,z))*U z ∂volume)=
      ∫⁻ z, ENNReal.ofReal (L.density (t,z))*
        U (z.1-g.initial.Lx/2,z.2-g.initial.Ly/2)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly := by
  let c : ℝ×ℝ:=(g.initial.Lx/2,g.initial.Ly/2)
  let V : ℝ×ℝ→ℝ≥0∞:=fun z=>ENNReal.ofReal (S.centeredDensity L (t,z))*U z
  have hV : Measurable V:=
    ((S.centeredDensity_measurable L).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul hU
  have hh:=(measurePreserving_add_right (volume : Measure (ℝ×ℝ)) (-c)).lintegral_comp hV
  rw [←hh]
  have he : (fun z : ℝ×ℝ=>V (z+ -c))=
      (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
        (fun z=>ENNReal.ofReal (L.density (t,z))*U (z.1-g.initial.Lx/2,z.2-g.initial.Ly/2)) := by
    funext z
    have hc : z+ -c=(z.1-g.initial.Lx/2,z.2-g.initial.Ly/2) := by
      ext <;> simp [c,sub_eq_add_neg]
    dsimp only [V]
    rw [hc,S.centeredDensity_translate L t z]
    by_cases hz : z∈Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly
    · rw [indicator_of_mem hz,indicator_of_mem hz]
    · rw [indicator_of_notMem hz,indicator_of_notMem hz]; simp
  change (∫⁻ z,V (z+ -c) ∂volume)=_
  rw [he,lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
  have hbase : (volume : Measure (ℝ×ℝ)).restrict (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly)=
      rectangleMeasure g.initial.Lx g.initial.Ly := (Measure.prod_restrict _ _).symm
  exact congrArg (fun μ=>∫⁻ z,ENNReal.ofReal (L.density (t,z))*
    U (z.1-g.initial.Lx/2,z.2-g.initial.Ly/2) ∂μ) hbase

/-- The centred zero extension remains a genuine nonnegative L1 density
on the common whole space. This is derived from the weak periodic limit. -/
theorem centeredDensity_integrable_nonnegative (L : S.StrongDensityLimit) :
    Integrable (S.centeredDensity L) ((volume : Measure ℝ).prod (volume : Measure (ℝ×ℝ))) ∧
    ∀ᵐ w ∂(volume : Measure ℝ).prod (volume : Measure (ℝ×ℝ)),0≤S.centeredDensity L w := by
  let c : ℝ×ℝ:=(g.initial.Lx/2,g.initial.Ly/2)
  let C : Set (ℝ×(ℝ×ℝ)):=univ ×ˢ (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly)
  let μ : Measure (ℝ×(ℝ×ℝ)):=(volume : Measure ℝ).prod (volume : Measure (ℝ×ℝ))
  have hC : MeasurableSet C:=MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hb : μ.restrict C=(volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly) := by
    dsimp [μ,C]
    rw [←Measure.prod_restrict,Measure.restrict_univ]
    have hh : (volume : Measure (ℝ×ℝ)).restrict (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly)=
      rectangleMeasure g.initial.Lx g.initial.Ly:=(Measure.prod_restrict _ _).symm
    rw [hh]
  have hi : Integrable (fun w=>L.density w) (μ.restrict C):=hb.symm ▸ L1.integrable_coeFn L.density
  have hn : ∀ᵐ w ∂μ.restrict C,0≤L.density w:=hb.symm ▸ L.nonnegative
  have hiI : Integrable (C.indicator (fun w=>L.density w)) μ:=
    (integrable_indicator_iff hC).mpr hi
  have hnI : ∀ᵐ w ∂μ,0≤C.indicator (fun v=>L.density v) w := by
    filter_upwards [(ae_restrict_iff' hC).mp hn] with w hw
    by_cases hc : w∈C
    · simpa only [indicator_of_mem hc] using hw hc
    · simp only [indicator_of_notMem hc,le_refl]
  have hmp : MeasurePreserving (fun w : ℝ×(ℝ×ℝ)=>(w.1,w.2+c)) μ μ:=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume c)
  have hemb : MeasurableEmbedding (fun w : ℝ×(ℝ×ℝ)=>(w.1,w.2+c)):=
    MeasurableEmbedding.id.prodMap (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have he : (fun w : ℝ×(ℝ×ℝ)=>C.indicator (fun v=>L.density v) (w.1,w.2+c))=S.centeredDensity L := by
    funext w
    change (C.indicator (fun v=>L.density v)) (w.1,w.2+c)=_
    by_cases hz : w.2+c∈Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly
    · have hc : (w.1,w.2+c)∈C:=⟨mem_univ _,hz⟩
      rw [indicator_of_mem hc]
      change L.density (w.1,w.2+c)=(Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
        (fun z=>L.density (w.1,z)) (w.2+c)
      rw [indicator_of_mem hz]
    · have hc : (w.1,w.2+c)∉C:=fun h=>hz h.2
      rw [indicator_of_notMem hc]
      change 0=(Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator (fun z=>L.density (w.1,z)) (w.2+c)
      rw [indicator_of_notMem hz]
  constructor
  · have hh:=(hmp.integrable_comp_emb hemb).mpr hiI
    change Integrable (fun w : ℝ×(ℝ×ℝ)=>C.indicator (fun v=>L.density v) (w.1,w.2+c)) μ at hh
    rw [he] at hh
    exact hh
  · rw [←he]
    exact hmp.quasiMeasurePreserving.ae hnI

/-- Every Borel nonnegative test of the actual centred law transfers to
its occupation density. Both sides are allowed to be infinite. -/
theorem centeredLaw_nonnegative_occupation_transfer (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (U : ℝ×(ℝ×ℝ)→ℝ≥0∞) (hU : Measurable U) :
    (∫⁻ t, ∫⁻ z,U (t,z) ∂(S.centeredLaw hg L t : Measure (ℝ×ℝ)) ∂compactTimeMeasure g.T)=
      ∫⁻ w, ENNReal.ofReal (L.density w)*U (w.1,(w.2.1-g.initial.Lx/2,w.2.2-g.initial.Ly/2))
        ∂S.occupationBase := by
  let F : ℝ×UnitAddTorus (Fin 2)→ℝ≥0∞:=fun w=>
    U (w.1,centeredTorusRepresentative g.initial.Lx g.initial.Ly w.2)
  have hF : Measurable F:=hU.comp (measurable_fst.prodMk
    ((centeredTorusRepresentative_measurable _ _).comp measurable_snd))
  have hleft : (∫⁻ t,∫⁻ z,U (t,z) ∂(S.centeredLaw hg L t : Measure (ℝ×ℝ))
      ∂compactTimeMeasure g.T)=∫⁻ w,F w ∂S.lawOccupation hg L := by
    change _=∫⁻ w,F w ∂(compactTimeMeasure g.T) ⊗ₘ
      narrowContinuousKernel (S.torusLawReal hg L) (S.torusLawReal_continuous hg L)
    rw [Measure.lintegral_compProd hF]
    apply lintegral_congr
    intro t
    exact lintegral_map' (hU.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (centeredTorusRepresentative_measurable _ _).aemeasurable
  rw [hleft,S.torus_occupation_measure_eq hg L,densityTorusOccupation,
    lintegral_map' hF.aemeasurable S.jointTorusPoint_continuous.measurable.aemeasurable]
  have hp : Measurable (fun w=>ENNReal.ofReal (L.density w)):=
    (Lp.stronglyMeasurable L.density).measurable.ennreal_ofReal
  rw [show (S.densityOccupation L)=S.occupationBase.withDensity (fun w=>ENNReal.ofReal (L.density w)) by rfl,
    lintegral_withDensity_eq_lintegral_mul S.occupationBase hp
      (g:=fun w=>F (S.jointTorusPoint w)) (hF.comp S.jointTorusPoint_continuous.measurable)]
  apply lintegral_congr_ae
  have hi : ∀ᵐ w ∂S.occupationBase, torusRectangleRepresentative g.initial.Lx g.initial.Ly
      (normalizedTorusPoint g.initial.Lx g.initial.Ly w.2)=w.2 :=
    Measure.quasiMeasurePreserving_snd.ae (torusRectangleRepresentative_inverse_ae
      g.initial.Lx g.initial.Ly g.initial.hLx g.initial.hLy)
  filter_upwards [hi] with w hw
  change ENNReal.ofReal (L.density w)*U (w.1,centeredTorusRepresentative g.initial.Lx g.initial.Ly
    (normalizedTorusPoint g.initial.Lx g.initial.Ly w.2))=_
  dsimp only [centeredTorusRepresentative]
  rw [hw]

end ClassicalSelectedFiniteDensitySequence
end
end LSV
