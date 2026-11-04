import LSV.RectangleFisherL1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- Translation invariance follows from the actual period and interval
change of variables; it is not supplied as an integral premise. -/
theorem periodic_Icc_integral_translate (L : ℝ) (hL : 0 ≤ L) (F : ℝ → ℝ)
    (hper : Function.Periodic F L) (h : ℝ) :
    (∫ x in Icc 0 L, F (x+h))=(∫ x in Icc 0 L, F x) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_comp_add_right]
  have hh := hper.intervalIntegral_add_eq h 0
  rw [zero_add,intervalIntegral.integral_of_le hL,← integral_Icc_eq_integral_Ioc] at hh
  simpa only [zero_add,add_zero,add_comm] using hh

/-- FTC along the unit segment handles positive and negative translations
with the same formula. The derivative is a genuine HasDerivAt. -/
theorem scalar_translation_pointwise (F F' : ℝ → ℝ) (hF' : Continuous F')
    (hd : ∀ x, HasDerivAt F (F' x) x) (x h : ℝ) :
    |F (x+h)-F x| ≤ |h| *(∫ s in Icc 0 1, |F' (x+s*h)|) := by
  have hi : (∫ s in Icc 0 1, F' (x+s*h)*h)=F (x+h)-F x := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    have hh : (∫ s in (0:ℝ)..1, F' (x+s*h)*h)=F (x+1*h)-F (x+0*h) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F (x+s*h))
      · intro s _
        have hm : HasDerivAt (fun u : ℝ => x+u*h) h s := by
          simpa only [id_eq,one_mul] using (((hasDerivAt_id s).mul_const h).const_add x)
        exact (hd (x+s*h)).comp s hm
      · exact ((hF'.comp (continuous_const.add (continuous_id.mul_const h))).mul_const h).intervalIntegrable 0 1
    simpa only [one_mul,zero_mul,add_zero] using hh
  have hn : |F (x+h)-F x| ≤ ∫ s in Icc 0 1, |F' (x+s*h)*h| := by
    rw [← hi]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict (Icc (0:ℝ) 1)) (fun s => F' (x+s*h)*h)
  simp_rw [abs_mul] at hn
  rw [integral_mul_const] at hn
  simpa only [mul_comm] using hn

/-- The spatial L1 translation estimate on an ordinary Lebesgue period is
proved from FTC, Fubini and periodicity. No Sobolev-translation assertion
is an independent premise. -/
theorem periodic_scalar_l1_translation (F F' : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hF : Continuous F) (hF' : Continuous F') (hper : Function.Periodic F L)
    (hd : ∀ x, HasDerivAt F (F' x) x) (h : ℝ) :
    (∫ x in Icc 0 L, |F (x+h)-F x|) ≤ |h| *(∫ x in Icc 0 L, |F' x|) := by
  have hderper := derivative_periodic F F' L hper hd
  have haper : Function.Periodic (fun x => |F' x|) L := fun x => congrArg abs (hderper x)
  have hc : Continuous (fun w : ℝ × ℝ => |F' (w.1+w.2*h)|) :=
    (hF'.comp (continuous_fst.add (continuous_snd.mul_const h))).abs
  have hmarg : Continuous (fun x => ∫ s in Icc (0:ℝ) 1, |F' (x+s*h)|) :=
    continuous_parametric_integral_of_continuous (μ := volume) (f := fun x s => |F' (x+s*h)|) hc isCompact_Icc
  have hleft : Continuous (fun x => |F (x+h)-F x|) :=
    ((hF.comp (continuous_id.add_const h)).sub hF).abs
  have hli : Integrable (fun x => |F (x+h)-F x|) (volume.restrict (Icc 0 L)) := hleft.integrableOn_Icc
  have hri : Integrable (fun x => |h| *(∫ s in Icc (0:ℝ) 1, |F' (x+s*h)|)) (volume.restrict (Icc 0 L)) :=
    (hmarg.const_mul |h|).integrableOn_Icc
  have hh := integral_mono hli hri
    (fun x => scalar_translation_pointwise F F' hF' hd x h)
  rw [integral_const_mul] at hh
  have he : (∫ x in Icc 0 L, ∫ s in Icc (0:ℝ) 1, |F' (x+s*h)|)=(∫ x in Icc 0 L, |F' x|) := by
    have hs := rectIntegral_swap L 1 (fun x s => |F' (x+s*h)|) hc
    change (∫ x in Icc 0 L, ∫ s in Icc (0:ℝ) 1, |F' (x+s*h)|)=
      (∫ s in Icc (0:ℝ) 1, ∫ x in Icc 0 L, |F' (x+s*h)|) at hs
    rw [hs]
    simp_rw [periodic_Icc_integral_translate L hL.le (fun x => |F' x|) haper]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      intervalIntegral.integral_const]
    simp
  rw [he] at hh
  exact hh

namespace TorusLSVData

theorem price_translation_L1_bound (d : TorusLSVData) (h : ℝ) :
    rectIntegral d.Lx d.Ly (fun x y => |d.p (x+h,y)-d.p (x,y)|) ≤ |h| *d.priceGradientL1 := by
  have hdiff : Continuous (fun z : ℝ × ℝ => |d.p (z.1+h,z.2)-d.p z|) :=
    ((d.sp.continuous.comp ((continuous_fst.add_const h).prodMk continuous_snd)).sub d.sp.continuous).abs
  have hdx : Continuous (fun z => |partialX d.p z|) := (smooth_partialX _ d.sp).continuous.abs
  have hds : Continuous (fun w : ℝ × ℝ => |d.p (w.2+h,w.1)-d.p (w.2,w.1)|) :=
    hdiff.comp (continuous_snd.prodMk continuous_fst)
  have hxs : Continuous (fun w : ℝ × ℝ => |partialX d.p (w.2,w.1)|) :=
    hdx.comp (continuous_snd.prodMk continuous_fst)
  have hleft : Continuous (fun y => ∫ x in Icc 0 d.Lx, |d.p (x+h,y)-d.p (x,y)|) :=
    continuous_parametric_integral_of_continuous (μ := volume) (f := fun y x => |d.p (x+h,y)-d.p (x,y)|) hds isCompact_Icc
  have hright : Continuous (fun y => ∫ x in Icc 0 d.Lx, |partialX d.p (x,y)|) :=
    continuous_parametric_integral_of_continuous (μ := volume) (f := fun y x => |partialX d.p (x,y)|) hxs isCompact_Icc
  have hl : Integrable (fun y => ∫ x in Icc 0 d.Lx, |d.p (x+h,y)-d.p (x,y)|)
      (volume.restrict (Icc 0 d.Ly)) := hleft.integrableOn_Icc
  have hr : Integrable (fun y => |h| *(∫ x in Icc 0 d.Lx, |partialX d.p (x,y)|))
      (volume.restrict (Icc 0 d.Ly)) := (hright.const_mul |h|).integrableOn_Icc
  have hh := integral_mono hl hr (fun y => periodic_scalar_l1_translation
    (fun x => d.p (x,y)) (fun x => partialX d.p (x,y)) d.Lx d.hLx
    (d.sp.continuous.comp (continuous_id.prodMk continuous_const))
    ((smooth_partialX _ d.sp).continuous.comp (continuous_id.prodMk continuous_const))
    (d.per_p.1 y) (fun x => smooth_slice_derivative_x _ d.sp x y) h)
  rw [integral_const_mul] at hh
  have he1 := rectIntegral_swap d.Lx d.Ly (fun x y => |d.p (x+h,y)-d.p (x,y)|) hdiff
  have he2 := rectIntegral_swap d.Lx d.Ly (fun x y => |partialX d.p (x,y)|) hdx
  change rectIntegral d.Ly d.Lx (fun y x => |d.p (x+h,y)-d.p (x,y)|) ≤
    |h| *rectIntegral d.Ly d.Lx (fun y x => |partialX d.p (x,y)|) at hh
  rw [← he1,← he2] at hh
  exact hh

theorem factor_translation_L1_bound (d : TorusLSVData) (h : ℝ) :
    rectIntegral d.Lx d.Ly (fun x y => |d.p (x,y+h)-d.p (x,y)|) ≤ |h| *d.factorGradientL1 := by
  have hdiff : Continuous (fun z : ℝ × ℝ => |d.p (z.1,z.2+h)-d.p z|) :=
    ((d.sp.continuous.comp (continuous_fst.prodMk (continuous_snd.add_const h))).sub d.sp.continuous).abs
  have hdy : Continuous (fun z => |partialY d.p z|) := (smooth_partialY _ d.sp).continuous.abs
  have hleft : Continuous (fun x => ∫ y in Icc 0 d.Ly, |d.p (x,y+h)-d.p (x,y)|) :=
    continuous_parametric_integral_of_continuous (μ := volume) (f := fun x y => |d.p (x,y+h)-d.p (x,y)|) hdiff isCompact_Icc
  have hright : Continuous (fun x => ∫ y in Icc 0 d.Ly, |partialY d.p (x,y)|) :=
    continuous_parametric_integral_of_continuous (μ := volume) (f := fun x y => |partialY d.p (x,y)|) hdy isCompact_Icc
  have hl : Integrable (fun x => ∫ y in Icc 0 d.Ly, |d.p (x,y+h)-d.p (x,y)|)
      (volume.restrict (Icc 0 d.Lx)) := hleft.integrableOn_Icc
  have hr : Integrable (fun x => |h| *(∫ y in Icc 0 d.Ly, |partialY d.p (x,y)|))
      (volume.restrict (Icc 0 d.Lx)) := (hright.const_mul |h|).integrableOn_Icc
  have hh := integral_mono hl hr (fun x => periodic_scalar_l1_translation
    (fun y => d.p (x,y)) (fun y => partialY d.p (x,y)) d.Ly d.hLy
    (d.sp.continuous.comp (continuous_const.prodMk continuous_id))
    ((smooth_partialY _ d.sp).continuous.comp (continuous_const.prodMk continuous_id))
    (d.per_p.2 x) (fun y => smooth_slice_derivative_y _ d.sp x y) h)
  rw [integral_const_mul] at hh
  exact hh

def spatialTranslationL1 (d : TorusLSVData) (h : ℝ × ℝ) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y => |d.p (x+h.1,y+h.2)-d.p (x,y)|)

theorem spatial_translation_L1_bound (d : TorusLSVData) (h : ℝ × ℝ) :
    d.spatialTranslationL1 h ≤ (|h.1|+|h.2|)*d.gradientL1 := by
  let X := fun z : ℝ × ℝ => |d.p (z.1+h.1,z.2)-d.p z|
  let Y := fun z : ℝ × ℝ => |d.p (z.1,z.2+h.2)-d.p z|
  have hX : Continuous X :=
    ((d.sp.continuous.comp ((continuous_fst.add_const h.1).prodMk continuous_snd)).sub d.sp.continuous).abs
  have hY : Continuous Y :=
    ((d.sp.continuous.comp (continuous_fst.prodMk (continuous_snd.add_const h.2))).sub d.sp.continuous).abs
  have hXs : Continuous (fun z : ℝ × ℝ => X (z.1,z.2+h.2)) :=
    hX.comp (continuous_fst.prodMk (continuous_snd.add_const h.2))
  have hDiff : Continuous (fun z : ℝ × ℝ => |d.p (z.1+h.1,z.2+h.2)-d.p z|) :=
    ((d.sp.continuous.comp ((continuous_fst.add_const h.1).prodMk (continuous_snd.add_const h.2))).sub d.sp.continuous).abs
  have hh := rectIntegral_mono_on d.Lx d.Ly _ _ hDiff (hXs.add hY) (fun z _ => by
    exact abs_sub_le (d.p (z.1+h.1,z.2+h.2)) (d.p (z.1,z.2+h.2)) (d.p z))
  change d.spatialTranslationL1 h ≤ rectIntegral d.Lx d.Ly (fun x y => X (x,y+h.2)+Y (x,y)) at hh
  rw [rectIntegral_add d.Lx d.Ly (fun x y => X (x,y+h.2)) (fun x y => Y (x,y)) hXs hY] at hh
  have he : rectIntegral d.Lx d.Ly (fun x y => X (x,y+h.2))=rectIntegral d.Lx d.Ly (fun x y => X (x,y)) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => periodic_Icc_integral_translate d.Ly d.hLy.le (fun y => X (x,y))
      (fun y => by
        change |d.p (x+h.1,y+d.Ly)-d.p (x,y+d.Ly)|=|d.p (x+h.1,y)-d.p (x,y)|
        rw [show d.p (x+h.1,y+d.Ly)=d.p (x+h.1,y) from d.per_p.2 (x+h.1) y,
          show d.p (x,y+d.Ly)=d.p (x,y) from d.per_p.2 x y]) h.2)
  rw [he] at hh
  have hx := d.price_translation_L1_bound h.1
  have hy := d.factor_translation_L1_bound h.2
  have hxp : 0 ≤ d.priceGradientL1 := integral_nonneg (fun x => integral_nonneg (fun y => abs_nonneg _))
  have hyp : 0 ≤ d.factorGradientL1 := integral_nonneg (fun x => integral_nonneg (fun y => abs_nonneg _))
  change d.spatialTranslationL1 h ≤ _ at hh
  dsimp [X,Y] at hh
  dsimp [gradientL1]
  nlinarith [mul_nonneg (abs_nonneg h.1) hyp,mul_nonneg (abs_nonneg h.2) hxp]
end TorusLSVData
end
end LSV
