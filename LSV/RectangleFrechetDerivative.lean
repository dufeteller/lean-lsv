import LSV.PeriodicConvolutionTestDerivative

open MeasureTheory Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Full Frechet differentiation of an integral over the actual rectangle.
The local integrable derivative bound is DERIVED from joint continuity on a
compact neighbourhood; it is not an additional assumption on an LSV density. -/
theorem hasFDerivAt_rectangle_parameter (Lx Ly : ℝ)
    (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (G : (ℝ × ℝ) × (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ))
    (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ z u, HasFDerivAt (fun w => F (w,u)) (G (z,u)) z) (z : ℝ × ℝ) :
    HasFDerivAt (fun w => ∫ u, F (w,u) ∂rectangleMeasure Lx Ly)
      (∫ u, G (z,u) ∂rectangleMeasure Lx Ly) z := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
    (hG.continuousOn : ContinuousOn G
      (Metric.closedBall z 1 ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
  have hb : ∀ᵐ u : ℝ × ℝ ∂rectangleMeasure Lx Ly,
      ∀ w ∈ Metric.ball z 1, ‖G (w,u)‖ ≤ C := by
    filter_upwards [rectangleMeasure_ae_mem Lx Ly] with u hu
    intro w hw
    exact hC (w,u) ⟨Metric.ball_subset_closedBall hw,hu⟩
  have hFs w : Continuous (fun u => F (w,u)) := hF.comp (continuous_const.prodMk continuous_id)
  have hGs w : Continuous (fun u => G (w,u)) := hG.comp (continuous_const.prodMk continuous_id)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := rectangleMeasure Lx Ly) (bound := fun _ => C) (Metric.ball_mem_nhds z zero_lt_one)
    (Filter.Eventually.of_forall (fun w => (hFs w).aestronglyMeasurable))
    (continuous_rect_integrable Lx Ly (fun x y => F (z,(x,y))) (hFs z))
    (hGs z).aestronglyMeasurable hb (integrable_const C)
    (ae_of_all _ (fun u w _ => hd w u))

/-- Even a merely continuous periodic kernel yields a totally differentiable
convolution with a smooth periodic test. The derivative is an actual Bochner
integral of the translated test derivative. -/
theorem periodicSpatialConvolution_differentiableAt (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K φ : ℝ × ℝ → ℝ) (hK : Continuous K) (hpK : PeriodicXY K Lx Ly)
    (hφ : ContDiff ℝ ∞ φ) (hpφ : PeriodicXY φ Lx Ly) (z : ℝ × ℝ) :
    DifferentiableAt ℝ (periodicSpatialConvolution Lx Ly K φ) z := by
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w => K w.2*φ (w.1-w.2)
  let G : (ℝ × ℝ) × (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ) :=
    fun w => K w.2 • fderiv ℝ φ (w.1-w.2)
  have hF : Continuous F := (hK.comp continuous_snd).mul
    (hφ.continuous.comp (continuous_fst.sub continuous_snd))
  have hG : Continuous G := (hK.comp continuous_snd).smul
    ((hφ.continuous_fderiv (by simp)).comp (continuous_fst.sub continuous_snd))
  have hd (w u : ℝ × ℝ) : HasFDerivAt (fun v => F (v,u)) (G (w,u)) w := by
    have hh := (((hφ.differentiable (by simp) (w-u)).hasFDerivAt).comp w
      ((hasFDerivAt_id w).sub_const u)).const_smul (K u)
    convert hh using 1 <;> simp [F,G,Function.comp_def]
    funext v
    rfl
  have hh := (hasFDerivAt_rectangle_parameter Lx Ly F G hF hG hd z).differentiableAt
  have he : periodicSpatialConvolution Lx Ly K φ =
      fun w => ∫ u, F (w,u) ∂rectangleMeasure Lx Ly := by
    funext w
    rw [periodicSpatialConvolution_commuted Lx Ly hLx hLy K φ hpK hpφ]
    exact rectIntegral_eq_product_integral Lx Ly _
      ((hK.mul (hφ.continuous.comp (continuous_const.sub continuous_id))))
  rw [he]
  exact hh

/-- Connection to the exact fderiv-based x derivative used by the generator. -/
theorem partialX_periodicSpatialConvolution (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K φ : ℝ × ℝ → ℝ) (hK : Continuous K) (hpK : PeriodicXY K Lx Ly)
    (hφ : ContDiff ℝ ∞ φ) (hpφ : PeriodicXY φ Lx Ly) (z : ℝ × ℝ) :
    partialX (periodicSpatialConvolution Lx Ly K φ) z =
      periodicSpatialConvolution Lx Ly K (partialX φ) z := by
  have hd := (periodicSpatialConvolution_differentiableAt Lx Ly hLx hLy K φ hK hpK hφ hpφ z).hasFDerivAt
  have hx := hd.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have he : deriv (fun s => periodicSpatialConvolution Lx Ly K φ (s,z.2)) z.1 =
      partialX (periodicSpatialConvolution Lx Ly K φ) z := hx.deriv
  rw [← he]
  exact coordinateX_periodicSpatialConvolution Lx Ly hLx hLy K φ hK hpK hφ hpφ z

theorem partialY_periodicSpatialConvolution (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K φ : ℝ × ℝ → ℝ) (hK : Continuous K) (hpK : PeriodicXY K Lx Ly)
    (hφ : ContDiff ℝ ∞ φ) (hpφ : PeriodicXY φ Lx Ly) (z : ℝ × ℝ) :
    partialY (periodicSpatialConvolution Lx Ly K φ) z =
      periodicSpatialConvolution Lx Ly K (partialY φ) z := by
  have hd := (periodicSpatialConvolution_differentiableAt Lx Ly hLx hLy K φ hK hpK hφ hpφ z).hasFDerivAt
  have hy := hd.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  have he : deriv (fun s => periodicSpatialConvolution Lx Ly K φ (z.1,s)) z.2 =
      partialY (periodicSpatialConvolution Lx Ly K φ) z := hy.deriv
  rw [← he]
  exact coordinateY_periodicSpatialConvolution Lx Ly hLx hLy K φ hK hpK hφ hpφ z

/-- The second and mixed derivatives are now the true generator derivatives,
not merely derivatives of coordinate sections. -/
theorem second_partials_periodicSpatialConvolution (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K φ : ℝ × ℝ → ℝ) (hK : Continuous K) (hpK : PeriodicXY K Lx Ly)
    (hφ : ContDiff ℝ ∞ φ) (hpφ : PeriodicXY φ Lx Ly) :
    partialX (partialX (periodicSpatialConvolution Lx Ly K φ)) =
      periodicSpatialConvolution Lx Ly K (partialX (partialX φ)) ∧
    partialY (partialX (periodicSpatialConvolution Lx Ly K φ)) =
      periodicSpatialConvolution Lx Ly K (partialY (partialX φ)) ∧
    partialY (partialY (periodicSpatialConvolution Lx Ly K φ)) =
      periodicSpatialConvolution Lx Ly K (partialY (partialY φ)) := by
  have hx := funext (partialX_periodicSpatialConvolution Lx Ly hLx hLy K φ hK hpK hφ hpφ)
  have hy := funext (partialY_periodicSpatialConvolution Lx Ly hLx hLy K φ hK hpK hφ hpφ)
  refine ⟨?_,?_,?_⟩
  · rw [hx]
    exact funext (partialX_periodicSpatialConvolution Lx Ly hLx hLy K (partialX φ) hK hpK
      (smooth_partialX _ hφ) (periodicXY_partialX φ Lx Ly hφ hpφ))
  · rw [hx]
    exact funext (partialY_periodicSpatialConvolution Lx Ly hLx hLy K (partialX φ) hK hpK
      (smooth_partialX _ hφ) (periodicXY_partialX φ Lx Ly hφ hpφ))
  · rw [hy]
    exact funext (partialY_periodicSpatialConvolution Lx Ly hLx hLy K (partialY φ) hK hpK
      (smooth_partialY _ hφ) (periodicXY_partialY φ Lx Ly hφ hpφ))
end
end LSV
