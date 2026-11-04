import LSV.ScalarPathMarginalCurve
import LSV.NarrowContinuousKernel

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Occupation of a continuous path law, as an actual push-forward measure. -/
def scalarPathOccupation (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ)) : Measure (ℝ × ℝ) :=
  ((volume.restrict (Ioc 0 T)).prod (P:Measure C(Icc (0:ℝ) T,ℝ))).map
    (fun p => (p.1,p.2 (scalarTimeClamp T hT p.1)))

instance scalarPathOccupation_finite (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ)) : IsFiniteMeasure (scalarPathOccupation T hT P) := by
  unfold scalarPathOccupation
  infer_instance

/-- Occupation of a narrowly continuous marginal curve. -/
def scalarCurveOccupation (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) :
    Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 T)) ⊗ₘ narrowContinuousKernel q hq

instance scalarCurveOccupation_finite (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) :
    IsFiniteMeasure (scalarCurveOccupation T q hq) := by
  unfold scalarCurveOccupation
  infer_instance

theorem scalarPathOccupation_integral_bounded (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ))
    (F : ℝ × ℝ → ℝ) (hF : Measurable F) (C : ℝ) (hb : ∀ z,|F z|≤C) :
    (∫ z,F z ∂scalarPathOccupation T hT P)=
      ∫ s in Ioc 0 T,∫ x,F (s,x) ∂(scalarPathMarginal T hT P s:Measure ℝ) := by
  let G := fun p : ℝ × C(Icc (0:ℝ) T,ℝ) => (p.1,p.2 (scalarTimeClamp T hT p.1))
  have hG : Measurable G := by fun_prop
  have hi : Integrable (F ∘ G) ((volume.restrict (Ioc 0 T)).prod (P:Measure C(Icc (0:ℝ) T,ℝ))) :=
    (integrable_const C).mono' (hF.comp hG).aestronglyMeasurable (ae_of_all _ (fun p => hb _))
  unfold scalarPathOccupation
  rw [integral_map_of_stronglyMeasurable hG hF.stronglyMeasurable,
    integral_prod (fun p : ℝ × C(Icc (0:ℝ) T,ℝ) => F (G p)) hi]
  apply integral_congr_ae
  exact ae_of_all _ (fun s => (scalarPathMarginal_integral T hT P s (fun x => F (s,x))
    (hF.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable).symm)

/-- Identification at the level of measures, so subsequent unbounded Borel
tests use the same occupation rather than test-dependent exceptional sets. -/
theorem scalarPathOccupation_eq_curve (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ)) :
    scalarPathOccupation T hT P=
      scalarCurveOccupation T (scalarPathMarginal T hT P) (scalarPathMarginal_continuous T hT P) := by
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro f g
  let F := fun z : ℝ × ℝ => f z.1*g z.2
  have hm : Measurable F := (f.continuous.measurable.comp measurable_fst).mul
    (g.continuous.measurable.comp measurable_snd)
  have hb (z : ℝ × ℝ) : |F z|≤‖f‖*‖g‖ := by
    rw [abs_mul]
    exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _)
      (abs_nonneg _) (norm_nonneg _)
  have hi : Integrable F
      (scalarCurveOccupation T (scalarPathMarginal T hT P) (scalarPathMarginal_continuous T hT P)) :=
    (integrable_const (‖f‖*‖g‖)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  exact (scalarPathOccupation_integral_bounded T hT P F hm _ hb).trans
    (Measure.integral_compProd hi).symm

end
end LSV
