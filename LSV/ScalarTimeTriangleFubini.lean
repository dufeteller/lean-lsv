import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fubini on the time triangle for a bounded Borel integrand. No time
continuity is assumed, including at either edge of the triangle. -/
theorem scalar_time_triangle_fubini
    (F : ℝ × ℝ → ℝ) (hF : Measurable F) (T C : ℝ) (hT : 0≤T)
    (hb : ∀ r∈Icc 0 T,∀ s∈Icc 0 T,‖F (r,s)‖≤C) :
    (∫ r in 0..T,∫ s in r..T,F (r,s))=
      ∫ s in 0..T,∫ r in 0..s,F (r,s) := by
  let G : ℝ × ℝ → ℝ := {z : ℝ × ℝ | z.1<z.2}.indicator F
  have hm : Measurable G := hF.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hC : 0≤C := (norm_nonneg (F (0,0))).trans (hb 0 ⟨le_rfl,hT⟩ 0 ⟨le_rfl,hT⟩)
  have hi : Integrable G ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
    apply (integrable_const C).mono' hm.aestronglyMeasurable
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (norm_indicator_le_norm_self _ _).trans (hb r ⟨hr.1.le,hr.2⟩ s ⟨hs.1.le,hs.2⟩)
  have hl (r : ℝ) (hr : r∈Ioc 0 T) :
      (∫ s in Ioc 0 T,G (r,s))=∫ s in r..T,F (r,s) := by
    have hg : (fun s=>G (r,s))=(Ioi r).indicator (fun s=>F (r,s)) := by
      funext s; simp [G,indicator]
    have he : Ioi r ∩ Ioc 0 T=Ioc r T := by
      ext s
      simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
      constructor
      · rintro ⟨hrs,h0,hT'⟩; exact ⟨hrs,hT'⟩
      · rintro ⟨hrs,hT'⟩; exact ⟨hrs,hr.1.trans hrs,hT'⟩
    rw [hg,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      he,intervalIntegral.integral_of_le hr.2]
  have hr (s : ℝ) (hs : s∈Ioc 0 T) :
      (∫ r in Ioc 0 T,G (r,s))=∫ r in 0..s,F (r,s) := by
    have hg : (fun r=>G (r,s))=(Iio s).indicator (fun r=>F (r,s)) := by
      funext r; simp [G,indicator]
    have he : Iio s ∩ Ioc 0 T=Ioo 0 s := by
      ext r
      simp only [mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo]
      constructor
      · rintro ⟨hrs,h0,hT'⟩; exact ⟨h0,hrs⟩
      · rintro ⟨h0,hrs⟩; exact ⟨hrs,h0,hrs.le.trans hs.2⟩
    rw [hg,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      he,intervalIntegral.integral_of_le hs.1.le,integral_Ioc_eq_integral_Ioo]
  rw [intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hT]
  calc
    _ = ∫ r in Ioc 0 T,∫ s in Ioc 0 T,G (r,s) := integral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hl r hr).symm)
    _ = ∫ s in Ioc 0 T,∫ r in Ioc 0 T,G (r,s) := integral_integral_swap hi
    _ = _ := integral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hr s hs)

end
end LSV
