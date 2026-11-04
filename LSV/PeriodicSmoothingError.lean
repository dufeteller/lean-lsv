import LSV.RectangleDoubleIntegral

open MeasureTheory Set
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem periodic_convolution_difference (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K p : ℝ × ℝ → ℝ) (hK : Continuous K) (hp : Continuous p)
    (hKper : PeriodicXY K Lx Ly) (hpper : PeriodicXY p Lx Ly)
    (hmass : rectIntegral Lx Ly (fun x y => K (x,y))=1) (z : ℝ × ℝ) :
    periodicSpatialConvolution Lx Ly K p z-p z=
      rectIntegral Lx Ly (fun x y => K (x,y)*(p (z-(x,y))-p z)) := by
  rw [periodicSpatialConvolution_commuted Lx Ly hLx hLy K p hKper hpper z]
  have hc : Continuous (fun u : ℝ × ℝ => K u*p (z-u)) :=
    hK.mul (hp.comp (continuous_const.sub continuous_id))
  have he : (fun x y => K (x,y)*(p (z-(x,y))-p z))=
      (fun x y => K (x,y)*p (z-(x,y))+(-p z)*K (x,y)) := by funext x y; ring
  rw [he,rectIntegral_add Lx Ly (fun x y => K (x,y)*p (z-(x,y))) (fun x y => (-p z)*K (x,y)) hc (continuous_const.mul hK),rectIntegral_const_mul,hmass]
  ring

/-- Smoothing error is bounded by an average of genuine spatial translations. -/
theorem periodic_convolution_error_translation_average (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K p : ℝ × ℝ → ℝ) (hK : Continuous K) (hp : Continuous p)
    (hKper : PeriodicXY K Lx Ly) (hpper : PeriodicXY p Lx Ly)
    (hK0 : ∀ z, 0 ≤ K z) (hmass : rectIntegral Lx Ly (fun x y => K (x,y))=1) :
    rectIntegral Lx Ly (fun x y => |periodicSpatialConvolution Lx Ly K p (x,y)-p (x,y)|) ≤
      rectIntegral Lx Ly (fun u v => K (u,v)*
        rectIntegral Lx Ly (fun x y => |p ((x,y)-(u,v))-p (x,y)|)) := by
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w => K w.2*|p (w.1-w.2)-p w.1|
  have hF : Continuous F := (hK.comp continuous_snd).mul
    ((hp.comp (continuous_fst.sub continuous_snd)).sub (hp.comp continuous_fst)).abs
  have hb := rectIntegral_mono_on Lx Ly
    (fun z => |periodicSpatialConvolution Lx Ly K p z-p z|)
    (fun z => rectIntegral Lx Ly (fun u v => F (z,(u,v))))
    ((periodicSpatialConvolution_continuous Lx Ly K p hK hp).sub hp).abs
    (rectIntegral_parameter_continuous Lx Ly (fun z u => F (z,u)) hF) (by
      intro z _
      rw [periodic_convolution_difference Lx Ly hLx hLy K p hK hp hKper hpper hmass z]
      have hh := abs_rectIntegral_le Lx Ly (fun u => K u*(p (z-u)-p z))
        (hK.mul ((hp.comp (continuous_const.sub continuous_id)).sub continuous_const))
      simpa only [F,abs_mul,abs_of_nonneg (hK0 _)] using hh)
  rw [rectIntegral_double_swap Lx Ly F hF] at hb
  have he (u : ℝ × ℝ) : rectIntegral Lx Ly (fun x y => F ((x,y),u))=
      K u*rectIntegral Lx Ly (fun x y => |p ((x,y)-u)-p (x,y)|) :=
    rectIntegral_const_mul Lx Ly (K u) _
  simpa only [he] using hb

/-- Quantitative removal of the spatial convolution for each actual smooth
LSV density, using only its already established L1 gradient. -/
theorem TorusLSVData.periodic_smoothing_error (d : TorusLSVData) (r : ℝ) (hr : 0 < r) :
    rectIntegral d.Lx d.Ly (fun x y =>
      |periodicSpatialConvolution d.Lx d.Ly (periodicProductKernel d.Lx d.Ly r) d.p (x,y)-d.p (x,y)|) ≤
      2*r*d.gradientL1 := by
  let K := periodicProductKernel d.Lx d.Ly r
  have hK := periodicProductKernel_continuous d.Lx d.Ly r
  have hK0 := periodicProductKernel_nonnegative d.Lx d.Ly r d.hLx d.hLy
  have hb := periodic_convolution_error_translation_average d.Lx d.Ly d.hLx.le d.hLy.le K d.p
    hK d.sp.continuous (periodicProductKernel_periodic d.Lx d.Ly r) d.per_p hK0
    (periodicProductKernel_integral d.Lx d.Ly r d.hLx d.hLy)
  have hg : 0 ≤ d.gradientL1 := by
    unfold TorusLSVData.gradientL1 TorusLSVData.priceGradientL1 TorusLSVData.factorGradientL1 rectIntegral
    positivity
  have hcont : Continuous (fun u : ℝ × ℝ =>
      rectIntegral d.Lx d.Ly (fun x y => |d.p ((x,y)-u)-d.p (x,y)|)) := by
    apply rectIntegral_parameter_continuous d.Lx d.Ly (fun u z => |d.p (z-u)-d.p z|)
    exact ((d.sp.continuous.comp (continuous_snd.sub continuous_fst)).sub
      (d.sp.continuous.comp continuous_snd)).abs
  have hm := rectIntegral_mono_on d.Lx d.Ly
    (fun u => K u*rectIntegral d.Lx d.Ly (fun x y => |d.p ((x,y)-u)-d.p (x,y)|))
    (fun u => (2*r*d.gradientL1)*K u) (hK.mul hcont) (continuous_const.mul hK) (by
      intro u _
      rcases u with ⟨ux,uy⟩
      let u : ℝ × ℝ := (ux,uy)
      have ht := d.spatial_translation_torus_bound (-u)
      have hk := periodicProductKernel_norm_weight d.Lx d.Ly r d.hLx d.hLy hr u
      have ht' : (rectIntegral d.Lx d.Ly (fun x y => |d.p ((x,y)-u)-d.p (x,y)|)) ≤
          (‖(u.1 : AddCircle d.Lx)‖+‖(u.2 : AddCircle d.Ly)‖)*d.gradientL1 := by
        simpa only [TorusLSVData.spatialTranslationL1,Prod.fst_neg,Prod.snd_neg,
          AddCircle.coe_neg,norm_neg,sub_eq_add_neg,Prod.mk_add_mk,Prod.neg_mk,u] using ht
      have hh := mul_le_mul_of_nonneg_left ht' (hK0 u)
      have hh' := mul_le_mul_of_nonneg_right hk hg
      dsimp [K,u] at *
      nlinarith)
  rw [rectIntegral_const_mul,periodicProductKernel_integral d.Lx d.Ly r d.hLx d.hLy,mul_one] at hm
  exact hb.trans hm
end
end LSV
