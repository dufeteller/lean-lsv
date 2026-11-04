import LSV.ScalarFrozenDefectLaw
import LSV.ScalarFrozenSignedParametrix
import LSV.GaussianVolterraSeriesIdentificationAE
import LSV.ContinuousDensityProbability
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- The law pairing is the actual density pairing whenever that time
slice represents the law. No change of the stochastic curve is made. -/
theorem scalarTerminalDefectLaw_eq_density
    (q : ℝ → ProbabilityMeasure ℝ) (a p : ℝ × ℝ → ℝ)
    (hp : Measurable p) (hp0 : ∀z,0≤p z) (s t y : ℝ)
    (hden : volume.withDensity (fun x=>ENNReal.ofReal (p (s,x)))=(q s:Measure ℝ)) :
    scalarTerminalDefectLaw q a t (s,y)=
      ∫ x,p (s,x)*scalarTerminalDefect a s t x y := by
  have hps : Measurable (fun x=>p (s,x)) := hp.comp (measurable_const.prodMk measurable_id)
  rw [scalarTerminalDefectLaw,← hden,integral_withDensity_ofReal _ _ hps.aemeasurable
    (ae_of_all _ (fun x=>hp0 (s,x)))]

/-- The potential of the true defect law is exactly the Volterra action
on the density. Endpoints are removed only through null sets. -/
theorem scalarTerminalDefectLaw_potential_eq_action
    (q : ℝ → ProbabilityMeasure ℝ) (a p : ℝ × ℝ → ℝ)
    (hp : Measurable p) (hp0 : ∀z,0≤p z) (t y : ℝ) (ht : 0<t)
    (hden : ∀s∈Ioc 0 t,volume.withDensity (fun x=>ENNReal.ofReal (p (s,x)))=(q s:Measure ℝ)) :
    (∫ s in 0..t,scalarTerminalDefectLaw q a t (s,y))=
      signedVolterraAction p (scalarFrozenSignedDefect a) (t,y) := by
  apply intervalIntegral.integral_congr_uIoo
  intro s hs
  rw [uIoo_of_le ht.le] at hs
  exact scalarTerminalDefectLaw_eq_density q a p hp hp0 s t y (hden s ⟨hs.1,hs.2.le⟩)

/-- The initial frozen kernel is integrable in the terminal variable even
though its variance is frozen at that variable. -/
theorem scalarTerminalFrozenGaussian_integrable_terminal
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi t x : ℝ) (ht : 0<t) (hlo : 0<lo)
    (hb : ∀s∈Icc 0 t,∀z,lo≤a (s,z) ∧ a (s,z)≤hi) :
    Integrable (fun y=>scalarTerminalFrozenGaussian a 0 t x y) := by
  have hhi : 0<hi := hlo.trans_le ((hb 0 ⟨le_rfl,ht.le⟩ x).1.trans (hb 0 ⟨le_rfl,ht.le⟩ x).2)
  have hbound := scalarFrozenSignedKernel_gaussian_bound a ha lo hi t hlo hb 0 t le_rfl ht le_rfl x
  have hG : Integrable (fun y=>gaussianHeatKernel (4*hi*t) (x-y)) := by
    have hI := gaussianHeatKernel_integrable (4*hi*t) (by positivity)
    have hm := (Measure.measurePreserving_neg volume).comp (measurePreserving_sub_right volume x)
    have hh := (hm.integrable_comp hI.aestronglyMeasurable).mpr hI
    convert hh using 1
    funext y
    dsimp only [Function.comp_def]
    congr 1
    ring
  have hm : Measurable (fun y=>scalarTerminalFrozenGaussian a 0 t x y) :=
    (scalarTerminalFrozenGaussian_joint_measurable a ha).comp
      ((measurable_const.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_id))
  apply (hG.const_mul (scalarFrozenLeadingBudget lo hi t)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ (fun y=>by
    simpa only [scalarFrozenSignedKernel,Real.norm_eq_abs,sub_zero,gaussianSpaceTimeKernel,gaussianTimeKernel_one,one_mul] using hbound y)

/-- Test separation turns the weak Duhamel identity into one density
identity almost everywhere at a fixed positive time. All Fubini steps
use the previously proved L1 budget of the actual defect law. -/
theorem scalar_density_duhamel_from_weak_identity
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a p : ℝ × ℝ → ℝ) (ha : Measurable a) (hp : Measurable p) (hp0 : ∀z,0≤p z)
    (t x lo hi : ℝ) (ht : 0<t) (hlo : 0<lo)
    (hb : ∀s∈Icc 0 t,∀z,lo≤a (s,z) ∧ a (s,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun z=>a (s,z)))
    (hden : ∀s∈Ioc 0 t,volume.withDensity (fun z=>ENNReal.ofReal (p (s,z)))=(q s:Measure ℝ))
    (hpi : Integrable (fun y=>p (t,y))) (hq0 : (q 0:Measure ℝ)=Measure.dirac x)
    (hweak : ∀φ : ℝ → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y,φ y ∂(q t:Measure ℝ))=
        (∫ z,(∫ y,φ y*scalarTerminalFrozenGaussian a 0 t z y) ∂(q 0:Measure ℝ))+
          ∫ s in 0..t,∫ y,φ y*scalarTerminalDefectLaw q a t (s,y)) :
    ∀ᵐ y,p (t,y)=scalarTerminalFrozenGaussian a 0 t x y+
      signedVolterraAction p (scalarFrozenSignedDefect a) (t,y) := by
  let V := fun y=>∫ s in 0..t,scalarTerminalDefectLaw q a t (s,y)
  have hH := scalarTerminalDefectLaw_integrable q hq a ha t lo hi ht hlo hb K hK
  have hV : Integrable V := by
    simpa only [V,intervalIntegral.integral_of_le ht.le] using hH.integral_prod_right
  have hZ := scalarTerminalFrozenGaussian_integrable_terminal a ha lo hi t x ht hlo hb
  have hEq : (fun y=>p (t,y))=ᵐ[volume](fun y=>scalarTerminalFrozenGaussian a 0 t x y+V y) := by
    apply ae_eq_of_integral_contDiff_smul_eq hpi.locallyIntegrable (hZ.add hV).locallyIntegrable
    intro φ hφ hk
    obtain ⟨B,hB⟩ := hφ.continuous.bounded_above_of_compact_support hk
    have hZφ := hZ.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have hVφ := hV.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have hHφ : Integrable (fun z : ℝ × ℝ=>φ z.2*scalarTerminalDefectLaw q a t z)
        ((volume.restrict (Ioc 0 t)).prod volume) :=
      hH.bdd_mul (hφ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ (fun z=>hB z.2))
    have hfub : (∫ y,φ y*V y)=∫ s in 0..t,∫ y,φ y*scalarTerminalDefectLaw q a t (s,y) := by
      simp only [V,intervalIntegral.integral_of_le ht.le,← integral_const_mul]
      exact (integral_integral_swap hHφ).symm
    simp only [smul_eq_mul,Pi.add_apply,mul_add]
    rw [integral_add hZφ hVφ,hfub]
    have he := hweak φ hφ hk
    have hpt : Measurable (fun y=>p (t,y)) := hp.comp (measurable_const.prodMk measurable_id)
    rw [hq0,integral_dirac,← hden t ⟨ht,le_rfl⟩,
      integral_withDensity_ofReal _ _ hpt.aemeasurable
        (ae_of_all _ (fun y=>hp0 (t,y)))] at he
    simpa only [mul_comm] using he
  filter_upwards [hEq] with y hy
  exact hy.trans (congrArg (fun v=>scalarTerminalFrozenGaussian a 0 t x y+v)
    (scalarTerminalDefectLaw_potential_eq_action q a p hp hp0 t y ht hden))

end
end LSV
