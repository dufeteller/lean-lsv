import LSV.Classical.CenteredOccupationDensity

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Exact occupation identity on the common, centred whole space. -/
theorem centeredLaw_zeroExtension_occupation_transfer (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (U : ℝ×(ℝ×ℝ)→ℝ≥0∞) (hU : Measurable U) :
    (∫⁻ t, ∫⁻ z,U (t,z) ∂(S.centeredLaw hg L t : Measure (ℝ×ℝ)) ∂compactTimeMeasure g.T)=
      ∫⁻ t, ∫⁻ z, ENNReal.ofReal (S.centeredDensity L (t,z))*U (t,z) ∂volume
        ∂compactTimeMeasure g.T := by
  rw [S.centeredLaw_nonnegative_occupation_transfer hg L U hU]
  have hp : Measurable (fun w : ℝ×(ℝ×ℝ)=>ENNReal.ofReal (L.density w)*
      U (w.1,(w.2.1-g.initial.Lx/2,w.2.2-g.initial.Ly/2))) :=
    (Lp.stronglyMeasurable L.density).measurable.ennreal_ofReal.mul
      (hU.comp (measurable_fst.prodMk ((measurable_snd.fst.sub_const _).prodMk
        (measurable_snd.snd.sub_const _))))
  change (∫⁻ w, _ ∂(compactTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly))=_
  rw [lintegral_prod _ hp.aemeasurable]
  apply lintegral_congr
  intro t
  exact (S.centeredDensity_lintegral L t (fun z=>U (t,z))
    (hU.comp (measurable_const.prodMk measurable_id))).symm

/-- For each Borel test, equality holds almost everywhere in time. The
exceptional set is obtained from actual occupation measures, not postulated. -/
theorem centeredLaw_zeroExtension_lintegral_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (U : ℝ×(ℝ×ℝ)→ℝ≥0∞) (hU : Measurable U) :
    (fun t=>∫⁻ z,U (t,z) ∂(S.centeredLaw hg L t : Measure (ℝ×ℝ))) =ᵐ[compactTimeMeasure g.T]
      (fun t=>∫⁻ z, ENNReal.ofReal (S.centeredDensity L (t,z))*U (t,z) ∂volume) := by
  have hV : Measurable (fun w : ℝ×UnitAddTorus (Fin 2)=>
      U (w.1,centeredTorusRepresentative g.initial.Lx g.initial.Ly w.2)) :=
    hU.comp (measurable_fst.prodMk ((centeredTorusRepresentative_measurable _ _).comp measurable_snd))
  have hF : Measurable (fun t=>∫⁻ z,U (t,z) ∂(S.centeredLaw hg L t : Measure (ℝ×ℝ))) := by
    convert hV.lintegral_kernel_prod_right' (κ:=narrowContinuousKernel
      (S.torusLawReal hg L) (S.torusLawReal_continuous hg L)) using 1
    funext t
    exact lintegral_map' (hU.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (centeredTorusRepresentative_measurable _ _).aemeasurable
  have hP : Measurable (fun w : ℝ×(ℝ×ℝ)=>ENNReal.ofReal (S.centeredDensity L w)*U w) :=
    (S.centeredDensity_measurable L).ennreal_ofReal.mul hU
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hF hP.lintegral_prod_right'
  intro A hA _
  let W : ℝ×(ℝ×ℝ)→ℝ≥0∞:=(Prod.fst ⁻¹' A).indicator U
  have hW : Measurable W:=hU.indicator (hA.preimage measurable_fst)
  have he:=S.centeredLaw_zeroExtension_occupation_transfer hg L W hW
  have hleft : (∫⁻ t,∫⁻ z,W (t,z) ∂(S.centeredLaw hg L t : Measure (ℝ×ℝ)) ∂compactTimeMeasure g.T)=
      ∫⁻ t in A,∫⁻ z,U (t,z) ∂(S.centeredLaw hg L t : Measure (ℝ×ℝ)) ∂compactTimeMeasure g.T := by
    rw [←lintegral_indicator hA]
    apply lintegral_congr
    intro t
    by_cases ht : t∈A <;> simp [W,ht]
  have hright : (∫⁻ t,∫⁻ z,ENNReal.ofReal (S.centeredDensity L (t,z))*W (t,z) ∂volume
      ∂compactTimeMeasure g.T)=
      ∫⁻ t in A,∫⁻ z,ENNReal.ofReal (S.centeredDensity L (t,z))*U (t,z) ∂volume
        ∂compactTimeMeasure g.T := by
    rw [←lintegral_indicator hA]
    apply lintegral_congr
    intro t
    by_cases ht : t∈A <;> simp [W,ht]
  exact hleft.symm.trans (he.trans hright)

/-- Actual law mass equals the mass of the same centred density on every
fixed Borel set, almost everywhere in time. -/
theorem centeredLaw_set_mass_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (A : Set (ℝ×ℝ)) (hA : MeasurableSet A) :
    (fun t=>(S.centeredLaw hg L t : Measure (ℝ×ℝ)) A)=ᵐ[compactTimeMeasure g.T]
      (fun t=>∫⁻ z in A,ENNReal.ofReal (S.centeredDensity L (t,z)) ∂volume) := by
  have h:=S.centeredLaw_zeroExtension_lintegral_timewise hg L
    (fun w=>(A.indicator (fun _=>1)) w.2)
    ((measurable_const.indicator hA).comp measurable_snd)
  filter_upwards [h] with t ht
  have hl : (∫⁻ z,(A.indicator (fun _=>1)) z ∂(S.centeredLaw hg L t : Measure (ℝ×ℝ)))=
      (S.centeredLaw hg L t : Measure (ℝ×ℝ)) A := by
    rw [lintegral_indicator hA]; simp
  have hr : (∫⁻ z,ENNReal.ofReal (S.centeredDensity L (t,z))*(A.indicator (fun _=>1)) z ∂volume)=
      ∫⁻ z in A,ENNReal.ofReal (S.centeredDensity L (t,z)) ∂volume := by
    rw [←lintegral_indicator hA]
    apply lintegral_congr
    intro z
    by_cases hz : z∈A <;> simp [hz]
  exact hl.symm.trans (ht.trans hr)

/-- The L1 mass on any Borel set is exactly its actual law mass, at almost
every time. This is the form used for spatial tails in strong compactness. -/
theorem centeredDensity_L1_set_mass_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (A : Set (ℝ×ℝ)) (hA : MeasurableSet A) :
    ∀ᵐ t ∂compactTimeMeasure g.T,
      Integrable (fun z=>S.centeredDensity L (t,z)) (volume : Measure (ℝ×ℝ)) ∧
      (∫ z in A,|S.centeredDensity L (t,z)| ∂volume)=
        ((S.centeredLaw hg L t : Measure (ℝ×ℝ)) A).toReal := by
  have hp:=S.centeredDensity_integrable_nonnegative L
  have hi:=hp.1.prod_right_ae.filter_mono (ae_mono (Measure.restrict_le_self (s:=Icc 0 g.T)))
  have hn:=(Measure.ae_ae_of_ae_prod hp.2).filter_mono
    (ae_mono (Measure.restrict_le_self (s:=Icc 0 g.T)))
  filter_upwards [hi,hn,S.centeredLaw_set_mass_timewise hg L A hA] with t hit hnt ht
  refine ⟨hit,?_⟩
  have hia:=hit.restrict (s:=A)
  have hna : ∀ᵐ z ∂(volume : Measure (ℝ×ℝ)).restrict A,0≤S.centeredDensity L (t,z):=
    hnt.filter_mono (ae_mono Measure.restrict_le_self)
  have habs : (fun z=>|S.centeredDensity L (t,z)|)=ᵐ[volume.restrict A]
      (fun z=>S.centeredDensity L (t,z)):=hna.mono (fun z hz=>abs_of_nonneg hz)
  rw [integral_congr_ae habs]
  have he:=ofReal_integral_eq_lintegral_ofReal hia hna
  rw [←ht] at he
  have hnon : 0≤∫ z in A,S.centeredDensity L (t,z) ∂volume:=integral_nonneg_of_ae hna
  exact (ENNReal.toReal_ofReal hnon).symm.trans (congrArg ENNReal.toReal he)

/-- Unit mass of the same zero extension, almost everywhere in time. -/
theorem centeredDensity_unit_mass_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) :
    ∀ᵐ t ∂compactTimeMeasure g.T,
      Integrable (fun z=>S.centeredDensity L (t,z)) (volume : Measure (ℝ×ℝ)) ∧
      (∫ z,|S.centeredDensity L (t,z)| ∂volume)=1 := by
  have h:=S.centeredDensity_L1_set_mass_timewise hg L univ MeasurableSet.univ
  filter_upwards [h] with t ht
  simpa using ht

/-- The exact L1 mass on a time slab. In particular the contribution near
the point initial time is its length, with no initial entropy assumption. -/
theorem centeredDensity_time_slab_mass (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (s t : ℝ) (hs : 0≤s) (hst : s≤t) (ht : t≤g.T) :
    (∫ u in Icc s t,∫ z,|S.centeredDensity L (u,z)| ∂volume ∂volume)=t-s := by
  have hsub : Icc s t⊆Icc 0 g.T:=fun u hu=>⟨hs.trans hu.1,hu.2.trans ht⟩
  have h:=(S.centeredDensity_unit_mass_timewise hg L).filter_mono
    (ae_mono (Measure.restrict_mono_set (μ:=volume) hsub))
  have he : (fun u=>∫ z,|S.centeredDensity L (u,z)| ∂volume)=ᵐ[volume.restrict (Icc s t)]
      (fun _=>(1:ℝ)):=h.mono (fun _ hu=>hu.2)
  rw [integral_congr_ae he]
  simp [Measure.real,Real.volume_Icc,sub_nonneg.mpr hst]

end ClassicalSelectedFiniteDensitySequence
end
end LSV
