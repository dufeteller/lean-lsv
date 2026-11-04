import LSV.SpaceTimeL2Pairing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fubini on a moving temporal window, justified from L2 bounds alone.
The product is integrated on its actual three-variable domain; no formal
interchange of nonintegrable expressions is used. -/
theorem spaceTime_L2_window_data
    (f g : ℝ × ℝ → ℝ) (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (volume.prod volume)) (hg : MemLp g 2 (volume.prod volume))
    (a b h k : ℝ) (hab : a≤b) (hh : 0≤h) :
    IntegrableOn (fun t => ∫ s in t..t+h,∫ x,f (s,x)*g (t+k,x)) (Ioc a b) ∧
    (∫ t in a..b,∫ s in t..t+h,∫ x,f (s,x)*g (t+k,x))=
      ∫ θ in 0..h,∫ t in a..b,∫ x,f (t+θ,x)*g (t+k,x) := by
  let μθ := volume.restrict (Ioc 0 h)
  let μt := volume.restrict (Ioc a b)
  let μx : Measure ℝ := volume
  let F := fun z : ℝ × (ℝ × ℝ) => f (z.2.1+z.1,z.2.2)*g (z.2.1+k,z.2.2)
  have hFmeas : Measurable F :=
    (hfm.comp ((measurable_fst.comp measurable_snd).add measurable_fst |>.prodMk
      (measurable_snd.comp measurable_snd))).mul
      (hgm.comp (((measurable_fst.comp measurable_snd).add_const k).prodMk
        (measurable_snd.comp measurable_snd)))
  have hslice (θ : ℝ) : Integrable (fun z : ℝ × ℝ => f (z.1+θ,z.2)*g (z.1+k,z.2))
      (μt.prod μx) := by
    have h1 := hf.comp_measurePreserving (realTimeTranslation_measurePreserving θ)
    have h2 := hg.comp_measurePreserving (realTimeTranslation_measurePreserving k)
    exact (h1.integrable_mul h2).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hnormcont : Continuous (fun θ : ℝ => ∫ t in Ioc a b,∫ x,
      ‖f (t+θ,x)‖*‖g (t+k,x)‖) :=
    (spaceTime_L2_shifted_pairing_continuous (fun z => ‖f z‖) (fun z => ‖g z‖)
      hf.norm hg.norm (Ioc a b)).comp (continuous_id.prodMk continuous_const)
  have hFnorm : Integrable (fun θ : ℝ => ∫ z : ℝ × ℝ,‖F (θ,z)‖ ∂(μt.prod μx)) μθ := by
    have he (θ : ℝ) : (∫ z : ℝ × ℝ,‖F (θ,z)‖ ∂(μt.prod μx))=
        ∫ t in Ioc a b,∫ x,‖f (t+θ,x)‖*‖g (t+k,x)‖ := by
      rw [integral_prod _ (hslice θ).norm]
      simp only [μt,μx,norm_mul]
    simp_rw [he]
    exact hnormcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF : Integrable F (μθ.prod (μt.prod μx)) :=
    (integrable_prod_iff hFmeas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hslice,hFnorm⟩
  have hAssoc := (measurePreserving_prodAssoc μθ μt μx).integrable_comp_of_integrable hF
  have hH : Integrable (fun z : ℝ × ℝ => ∫ x,f (z.2+z.1,x)*g (z.2+k,x)) (μθ.prod μt) :=
    hAssoc.integral_prod_left
  have he (t : ℝ) : (∫ s in t..t+h,∫ x,f (s,x)*g (t+k,x))=
      ∫ θ in 0..h,∫ x,f (t+θ,x)*g (t+k,x) := by
    rw [intervalIntegral.integral_comp_add_left (fun s => ∫ x,f (s,x)*g (t+k,x)) t]
    simp only [add_zero]
  refine ⟨?_,?_⟩
  · simp_rw [he,intervalIntegral.integral_of_le hh]
    exact hH.integral_prod_right
  · simp_rw [he,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hh]
    exact (integral_integral_swap hH).symm

end
end LSV
