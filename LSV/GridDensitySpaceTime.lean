import LSV.ActualGridDensity

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def rectangleMeasure (Lx Ly : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc 0 Lx)).prod (volume.restrict (Icc 0 Ly))

instance rectangleMeasure_finite (Lx Ly : ℝ) : IsFiniteMeasure (rectangleMeasure Lx Ly) := by
  unfold rectangleMeasure
  infer_instance

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

theorem gridDensity_space_time_integrable (s : g.FiniteFourierTrajectory m κ) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => s.gridDensity w.1 w.2)
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
  apply (integrable_prod_iff s.gridDensity_measurable.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ (fun t => continuous_rect_integrable g.initial.Lx g.initial.Ly (fun x y => s.gridDensity t (x,y)) (s.gridDensity_smooth_slice t).continuous)
  · have hi := s.gridDensity_functional_integrable
      (fun p => rectIntegral g.initial.Lx g.initial.Ly (fun x y => p (x,y))) (by simp [rectIntegral])
    apply hi.congr
    apply ae_of_all
    intro t
    have hn : (fun z => ‖s.gridDensity t z‖)=s.gridDensity t := by
      funext z
      exact Real.norm_of_nonneg (s.gridDensity_nonnegative t z)
    change rectIntegral g.initial.Lx g.initial.Ly (fun x y => s.gridDensity t (x,y)) =
      (∫ z, ‖s.gridDensity t z‖ ∂rectangleMeasure g.initial.Lx g.initial.Ly)
    rw [hn]
    exact rectIntegral_eq_product_integral _ _ _ (s.gridDensity_smooth_slice t).continuous

/-- Full space-time mass, from the same density and ordinary rectangular
Lebesgue measures. This is not a postulated occupation measure. -/
theorem gridDensity_space_time_integral (s : g.FiniteFourierTrajectory m κ) :
    (∫ w : ℝ × (ℝ × ℝ), s.gridDensity w.1 w.2
      ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=(N:ℝ)*g.tau := by
  rw [integral_prod _ s.gridDensity_space_time_integrable]
  have he (t : ℝ) : (∫ z, s.gridDensity t z ∂rectangleMeasure g.initial.Lx g.initial.Ly)=
      rectIntegral g.initial.Lx g.initial.Ly (fun x y => s.gridDensity t (x,y)) :=
    (rectIntegral_eq_product_integral _ _ _ (s.gridDensity_smooth_slice t).continuous).symm
  simp_rw [he]
  rw [s.gridDensity_functional_integral
    (fun p => rectIntegral g.initial.Lx g.initial.Ly (fun x y => p (x,y))) (by simp [rectIntegral])]
  simp only [s.mass,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Positivity turns the genuine space-time L1 norm into its total mass. -/
theorem gridDensity_space_time_L1 (s : g.FiniteFourierTrajectory m κ) :
    (∫ w : ℝ × (ℝ × ℝ), |s.gridDensity w.1 w.2|
      ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=(N:ℝ)*g.tau := by
  simp_rw [abs_of_nonneg (s.gridDensity_nonnegative _ _)]
  exact s.gridDensity_space_time_integral

def gridSpatialDifference (s : g.FiniteFourierTrajectory m κ) (h : ℝ × ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  s.gridDensity w.1 (w.2.1+h.1,w.2.2+h.2)-s.gridDensity w.1 w.2

theorem gridSpatialDifference_measurable (s : g.FiniteFourierTrajectory m κ) (h : ℝ × ℝ) :
    Measurable (s.gridSpatialDifference h) := by
  have hm : Measurable (fun w : ℝ × (ℝ × ℝ) => (w.1,(w.2.1+h.1,w.2.2+h.2))) := by fun_prop
  exact (s.gridDensity_measurable.comp hm).sub s.gridDensity_measurable

theorem gridSpatialDifference_abs_integrable (s : g.FiniteFourierTrajectory m κ) (h : ℝ × ℝ) :
    Integrable (fun w => |s.gridSpatialDifference h w|)
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
  let K : (ℝ × ℝ → ℝ) → ℝ := fun p =>
    rectIntegral g.initial.Lx g.initial.Ly (fun x y => |p (x+h.1,y+h.2)-p (x,y)|)
  have hK : K (fun _ => 0)=0 := by simp [K,rectIntegral]
  have hcont (t : ℝ) : Continuous (fun z : ℝ × ℝ => |s.gridDensity t (z.1+h.1,z.2+h.2)-s.gridDensity t z|) :=
    (((s.gridDensity_smooth_slice t).continuous.comp
      ((continuous_fst.add_const h.1).prodMk (continuous_snd.add_const h.2))).sub
      (s.gridDensity_smooth_slice t).continuous).abs
  apply (integrable_prod_iff (continuous_abs.measurable.comp (s.gridSpatialDifference_measurable h)).aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ (fun t => continuous_rect_integrable g.initial.Lx g.initial.Ly (fun x y => |s.gridDensity t (x+h.1,y+h.2)-s.gridDensity t (x,y)|) (hcont t))
  · apply (s.gridDensity_functional_integrable K hK).congr
    apply ae_of_all
    intro t
    change K (s.gridDensity t) = (∫ z,
      ‖|s.gridDensity t (z.1+h.1,z.2+h.2)-s.gridDensity t z|‖
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)
    simp only [Real.norm_eq_abs,abs_abs]
    exact rectIntegral_eq_product_integral g.initial.Lx g.initial.Ly _ (hcont t)

/-- The actual L1 spatial translation of the space-time density equals the
sum estimated before; no compactness or space-time translation formula is
assumed. -/
theorem gridSpatialDifference_integral (s : g.FiniteFourierTrajectory m κ) (h : ℝ × ℝ) :
    (∫ w, |s.gridSpatialDifference h w|
      ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=
      ∑ i : Fin N, g.tau*(s.D i.succ).spatialTranslationL1 h := by
  let K : (ℝ × ℝ → ℝ) → ℝ := fun p =>
    rectIntegral g.initial.Lx g.initial.Ly (fun x y => |p (x+h.1,y+h.2)-p (x,y)|)
  have hK : K (fun _ => 0)=0 := by simp [K,rectIntegral]
  rw [integral_prod _ (s.gridSpatialDifference_abs_integrable h)]
  have he (t : ℝ) : (∫ z, |s.gridSpatialDifference h (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly)=
      K (s.gridDensity t) := by
    apply (rectIntegral_eq_product_integral _ _ _ _).symm
    exact (((s.gridDensity_smooth_slice t).continuous.comp
      ((continuous_fst.add_const h.1).prodMk (continuous_snd.add_const h.2))).sub
      (s.gridDensity_smooth_slice t).continuous).abs
  simp_rw [he]
  rw [s.gridDensity_functional_integral K hK]
  apply Finset.sum_congr rfl
  intro i _
  unfold K TorusLSVData.spatialTranslationL1
  rw [(s.profile i.succ).1,(s.profile i.succ).2.1]

theorem gridDensity_spatial_translation_bound (s : g.FiniteFourierTrajectory m κ)
    (T B : ℝ) (hTime : (N:ℝ)*g.tau=T)
    (hF : (∑ i : Fin N, g.tau*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B)
    (h : ℝ × ℝ) :
    (∫ w, |s.gridSpatialDifference h w|
      ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))^2 ≤
      2*T*B*(|h.1|+|h.2|)^2 := by
  rw [s.gridSpatialDifference_integral h]
  exact s.spatial_translation_sum_squared g.positive_tau.le T hTime B hF h
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
