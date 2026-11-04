import LSV.RootRawGradientBudget
import LSV.Classical.ActualWeakRootTimeEstimates
import LSV.Classical.ActualTimewiseLawTransfer

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- A weak raw derivative of the same unit-mass density has its mixed
Lr(time;L1(space)) budget from the already constructed weak root. -/
theorem actual_raw_derivative_mixed_budget (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (D : ℝ × (ℝ × ℝ)→ℝ) (v : ℝ × ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D v)
    (hz : ∀ w,L.density w=0→D w=0)
    (rExp : ℝ) (hr : 1 < rExp)
    (hroot : MemLp (fun w=>rootGradient (1/rExp) (L.density w) (D w))
      (ENNReal.ofReal rExp) (activeRectMeasure g.T g.initial.Lx g.initial.Ly))
    (δ : ℝ) (hδ : 0<δ) (hδT : δ<g.T) :
    IntegrableOn (fun t=>(∫ z,|D (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly)^rExp)
      (Ioc δ g.T) ∧
    (∫ t in δ..g.T,(∫ z,|D (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly)^rExp)≤
      rExp^rExp*(∫ t in δ..g.T,∫ z,|rootGradient (1/rExp) (L.density (t,z)) (D (t,z))|^rExp
        ∂rectangleMeasure g.initial.Lx g.initial.Ly) := by
  have hsub : Ioc δ g.T⊆Ioc 0 g.T := fun t ht=>⟨hδ.trans ht.1,ht.2⟩
  have hle : (volume.restrict (Ioc δ g.T)).prod (rectangleMeasure g.initial.Lx g.initial.Ly)≤
      activeRectMeasure g.T g.initial.Lx g.initial.Ly :=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hmass := S.actual_density_mass_timewise hg L
  have he : compactTimeMeasure g.T=activeTimeMeasure g.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm
  rw [he] at hmass
  have hh := raw_gradient_mixed_time_budget (volume.restrict (Ioc δ g.T))
    (rectangleMeasure g.initial.Lx g.initial.Ly) L.density D rExp hr
    (hw.1.mono_measure hle) ((S.actual_density_active_rect_L1 L).2.1.filter_mono (ae_mono hle))
    (ae_restrict_of_ae_restrict_of_subset hsub hmass) (hw.2.1.mono_measure hle)
    (ae_of_all _ hz) ((integrable_abs_rpow_of_memLp (by linarith) hroot).mono_measure hle)
  exact ⟨hh.1,by simpa only [intervalIntegral.integral_of_le hδT.le] using hh.2⟩

/-- The root Lr norm is exactly the mass, for every admissible exponent;
there is no expanding-volume constant. -/
theorem actual_root_mass_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (rExp : ℝ) (hr : 0<rExp) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      (∫ z,|(L.density (t,z))^(1/rExp)|^rExp
        ∂rectangleMeasure g.initial.Lx g.initial.Ly)=1 := by
  have hmass := S.actual_density_mass_timewise hg L
  have he : compactTimeMeasure g.T=activeTimeMeasure g.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm
  rw [he] at hmass
  filter_upwards [hmass,Measure.ae_ae_of_ae_prod (S.actual_density_active_rect_L1 L).2.1]
    with t hm hp
  calc
    _ = ∫ z,L.density (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly := by
      apply integral_congr_ae
      filter_upwards [hp] with z hz
      rw [abs_of_nonneg (Real.rpow_nonneg hz _),← Real.rpow_mul hz,
        div_mul_cancel₀ 1 hr.ne',Real.rpow_one]
    _ = 1 := hm

/-- Integrated root mass on the same positive-time interval. -/
theorem actual_root_integral_time (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (rExp : ℝ) (hr : 0<rExp)
    (δ : ℝ) (hδ : 0<δ) (hδT : δ<g.T) :
    (∫ t in δ..g.T,∫ z,|(L.density (t,z))^(1/rExp)|^rExp
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)=g.T-δ := by
  rw [intervalIntegral.integral_of_le hδT.le]
  have he := ae_restrict_of_ae_restrict_of_subset
    (show Ioc δ g.T⊆Ioc 0 g.T from fun t ht=>⟨hδ.trans ht.1,ht.2⟩)
    (S.actual_root_mass_timewise hg L rExp hr)
  calc
    _ = ∫ _ in Ioc δ g.T,(1:ℝ) := integral_congr_ae he
    _ = _ := by simp [Measure.real,Real.volume_Ioc,hδT.le]

end ClassicalSelectedFiniteDensitySequence
end
end LSV
