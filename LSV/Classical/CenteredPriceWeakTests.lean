import LSV.Classical.CenteredFieldTransfer
import LSV.Classical.WeakTorusSpatialTestFibres
import LSV.SmoothCompactSpaceTimeTests

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The true raw price derivative can be tested after centring against every
space-time compact test interior to the cell. There is no assertion of a
weak derivative across the zero-extension boundary. No new density or
derivative is selected in this translation. -/
theorem centered_price_spaceTime_test (L : S.StrongDensityLimit)
    (D : ℝ×(ℝ×ℝ)→ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (κ : Measure ℝ) [SFinite κ] (hκ : κ≤activeTimeMeasure g.T)
    (φ : smoothCompactSpaceTimeTests)
    (hsφ : ∀ w∈tsupport (φ : ℝ×(ℝ×ℝ)→ℝ),
      w.2+(g.initial.Lx/2,g.initial.Ly/2)∈Ioo 0 g.initial.Lx ×ˢ Ioo 0 g.initial.Ly) :
    (∫ w,centeredSpaceTimeField g.initial.Lx g.initial.Ly D w*φ w ∂κ.prod volume)=
      -(∫ w,S.centeredDensity L w*spaceTimeTestSpatialDerivative (1,0) φ w ∂κ.prod volume) := by
  let c : ℝ×ℝ:=(g.initial.Lx/2,g.initial.Ly/2)
  let ν:=rectangleMeasure g.initial.Lx g.initial.Ly
  have hbase : κ.prod ν≤(activeTimeMeasure g.T).prod ν:=Measure.prod_mono hκ le_rfl
  have hDi : Integrable D (κ.prod ν):=hw.2.1.mono_measure hbase
  have hpi : Integrable (fun w=>L.density w) (κ.prod ν):=hw.1.mono_measure hbase
  obtain ⟨C,hC⟩:=φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hderiv:=spaceTimeTestSpatialDerivative_smooth (1,0) φ
  obtain ⟨A,hA⟩:=(spaceTimeTestSpatialDerivative_compact (1,0) φ).exists_bound_of_continuous
    hderiv.continuous
  rw [(centeredSpaceTimeField_test_integral κ g.initial.Lx g.initial.Ly D φ hDi
    φ.property.1.continuous.measurable C hC).2]
  rw [S.centeredDensity_eq_centeredSpaceTimeField L,
    (centeredSpaceTimeField_test_integral κ g.initial.Lx g.initial.Ly L.density
      (spaceTimeTestSpatialDerivative (1,0) φ) hpi hderiv.continuous.measurable A hA).2]
  have htestm : Measurable (fun w : ℝ×(ℝ×ℝ)=>φ (w.1,w.2-c)):=
    φ.property.1.continuous.measurable.comp (measurable_fst.prodMk (measurable_snd.sub_const _))
  have hderivm : Measurable (fun w : ℝ×(ℝ×ℝ)=>spaceTimeTestSpatialDerivative (1,0) φ (w.1,w.2-c)):=
    hderiv.continuous.measurable.comp (measurable_fst.prodMk (measurable_snd.sub_const _))
  have hiD : Integrable (fun w=>D w*φ (w.1,w.2-c)) (κ.prod ν):=
    hDi.mul_bdd htestm.aestronglyMeasurable (ae_of_all _ (fun w=>hC _))
  have hip : Integrable (fun w=>L.density w*spaceTimeTestSpatialDerivative (1,0) φ (w.1,w.2-c))
      (κ.prod ν):=hpi.mul_bdd hderivm.aestronglyMeasurable (ae_of_all _ (fun w=>hA _))
  rw [integral_prod _ hiD,integral_prod _ hip,←integral_neg]
  have htime:=ae_mono hκ (periodic_price_full_spatial_tests_timewise g.T
    g.initial.Lx g.initial.Ly g.initial.hLx g.initial.hLy L.density D hw)
  apply integral_congr_ae
  filter_upwards [htime] with t ht
  let ψ : ℝ×ℝ→ℝ:=fun z=>φ (t,z-c)
  have hψ : ContDiff ℝ ∞ ψ:=φ.property.1.comp
    (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
  have htrace : ∀ y,ψ (g.initial.Lx,y)=ψ (0,y) := by
    intro y
    have htop : φ (t,(g.initial.Lx,y)-c)=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      have hh:=hsφ _ hz
      change ((g.initial.Lx,y)-c)+c∈Ioo 0 g.initial.Lx ×ˢ Ioo 0 g.initial.Ly at hh
      rw [sub_add_cancel] at hh
      exact (lt_irrefl _) hh.1.2
    have hbottom : φ (t,(0,y)-c)=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      have hh:=hsφ _ hz
      change ((0,y)-c)+c∈Ioo 0 g.initial.Lx ×ˢ Ioo 0 g.initial.Ly at hh
      rw [sub_add_cancel] at hh
      exact (lt_irrefl _) hh.1.1
    exact htop.trans hbottom.symm
  have hh:=ht.2.2 ψ hψ htrace
  have he (z : ℝ×ℝ) : partialX ψ z=spaceTimeTestSpatialDerivative (1,0) φ (t,z-c):=
    spaceTimeTest_slice_translate_derivative φ t z c (1,0)
  simpa only [ψ,he] using hh

end ClassicalSelectedFiniteDensitySequence
end
end LSV
