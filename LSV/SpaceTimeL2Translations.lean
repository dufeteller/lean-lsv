import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Time translation leaves the spatial coordinate unchanged. -/
def realTimeTranslation (h : ℝ) : C(ℝ × ℝ,ℝ × ℝ) :=
  ⟨fun z => (z.1+h,z.2),by fun_prop⟩

theorem realTimeTranslation_measurePreserving (h : ℝ) :
    MeasurePreserving (realTimeTranslation h) (volume.prod volume) (volume.prod volume) :=
  (measurePreserving_add_right volume h).prod (MeasurePreserving.id volume)

theorem realTimeTranslation_continuous : Continuous realTimeTranslation := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ℝ × (ℝ × ℝ) => (z.2.1+z.1,z.2.2))
  fun_prop

/-- Strong continuity of time translations in space-time L2. This applies
to the zero extension of a merely measurable finite-horizon density. -/
theorem spaceTime_L2_translation_continuous
    (f : Lp ℝ 2 (volume.prod volume : Measure (ℝ × ℝ))) :
    Continuous (fun h => Lp.compMeasurePreserving (realTimeTranslation h)
      (realTimeTranslation_measurePreserving h) f) := by
  exact continuous_const.compMeasurePreservingLp realTimeTranslation_continuous
    realTimeTranslation_measurePreserving (by norm_num)

/-- Translation continuity stated for actual representatives and squared
Lebesgue integrals, rather than only abstract Lp equivalence classes. -/
theorem spaceTime_L2_translation_square_tendsto
    (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 (volume.prod volume)) :
    Tendsto (fun h : ℝ => ∫ z : ℝ × ℝ,(f (z.1+h,z.2)-f z)^2 ∂(volume.prod volume))
      (𝓝 0) (𝓝 0) := by
  let F := hf.toLp f
  let G := fun h => Lp.compMeasurePreserving (realTimeTranslation h)
    (realTimeTranslation_measurePreserving h) F
  have hG : Continuous G := spaceTime_L2_translation_continuous F
  have hG0 : G 0=F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving F (realTimeTranslation_measurePreserving 0)] with z hz
    change (G 0) z=F (z.1+0,z.2) at hz
    simpa only [add_zero,Prod.mk.eta] using hz
  have he (h : ℝ) : (∫ z : ℝ × ℝ,(f (z.1+h,z.2)-f z)^2 ∂(volume.prod volume))=‖G h-F‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    have hF := hf.coeFn_toLp
    have hshift := (realTimeTranslation_measurePreserving h).quasiMeasurePreserving.ae hF
    filter_upwards [Lp.coeFn_sub (G h) F,
      Lp.coeFn_compMeasurePreserving F (realTimeTranslation_measurePreserving h),hF,hshift]
      with z hsub hg hbase hshift
    change (G h) z=F (z.1+h,z.2) at hg
    change F z=f z at hbase
    change F (z.1+h,z.2)=f (z.1+h,z.2) at hshift
    rw [hsub]
    change (f (z.1+h,z.2)-f z)^2=((G h) z-F z)*((G h) z-F z)
    rw [hg]
    rw [hbase,hshift,pow_two]
  simp_rw [he]
  have hh : Continuous (fun h => ‖G h-F‖^2) := (hG.sub continuous_const).norm.pow 2
  simpa only [hG0,sub_self,norm_zero,zero_pow (by norm_num : 2≠0)] using hh.tendsto 0

end
end LSV
