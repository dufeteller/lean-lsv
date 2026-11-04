import LSV.ScalarFrozenGaussianDefect
import LSV.ScalarFrozenGaussianHigherDerivatives

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Joint measurability of the oriented integrated variance. No continuity
in time, density or integrability assumption is needed for measurability;
the ellipticity hypotheses separately supply its actual integrability. -/
theorem scalarFrozenVariance_joint_measurable (a : ℝ × ℝ → ℝ) (ha : Measurable a) :
    Measurable (fun w : (ℝ × ℝ) × ℝ=>scalarFrozenVariance a w.1.1 w.1.2 w.2) := by
  have hset : MeasurableSet {z : ((ℝ × ℝ) × ℝ) × ℝ | z.1.1.1<z.2 ∧ z.2≤z.1.1.2} :=
    (measurableSet_lt measurable_fst.fst.fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst.snd)
  have hF : Measurable (fun z : ((ℝ × ℝ) × ℝ) × ℝ=>
      if z.1.1.1<z.2 ∧ z.2≤z.1.1.2 then a (z.2,z.1.2) else 0) :=
    (ha.comp (measurable_snd.prodMk measurable_fst.snd)).ite hset measurable_const
  have hi : Measurable (fun w : (ℝ × ℝ) × ℝ=>∫ u in Ioc w.1.1 w.1.2,a (u,w.2)) := by
    convert (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable using 1
    funext w
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ (fun u=>by simp only [Set.indicator_apply,Set.mem_Ioc])
  have hr := hi.comp ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)
  exact hi.sub hr

/-- Composition form avoids forcing consumers to adopt a particular tuple
association for the time and space parameters. -/
theorem scalarFrozenVariance_measurable_comp {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t y : Ω → ℝ)
    (hs : Measurable s) (ht : Measurable t) (hy : Measurable y) :
    Measurable (fun w=>scalarFrozenVariance a (s w) (t w) (y w)) :=
  (scalarFrozenVariance_joint_measurable a ha).comp ((hs.prodMk ht).prodMk hy)

theorem scalarTerminalFrozenGaussian_joint_measurable
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ)=>
      scalarTerminalFrozenGaussian a w.1.1 w.1.2 w.2.1 w.2.2) := by
  have hA : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ)=>
      scalarFrozenVariance a w.1.1 w.1.2 w.2.2) :=
    scalarFrozenVariance_measurable_comp a ha _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd.snd
  unfold scalarTerminalFrozenGaussian
  fun_prop

theorem scalarTerminalDefect_joint_measurable
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ)=>
      scalarTerminalDefect a w.1.1 w.1.2 w.2.1 w.2.2) := by
  have hA : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ)=>
      scalarFrozenVariance a w.1.1 w.1.2 w.2.2) :=
    scalarFrozenVariance_measurable_comp a ha _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd.snd
  have ha1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ)=>a (w.1.1,w.2.1)) :=
    ha.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have ha2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ)=>a (w.1.1,w.2.2)) :=
    ha.comp (measurable_fst.fst.prodMk measurable_snd.snd)
  unfold scalarTerminalDefect scalarGaussianFirst scalarGaussianSecond
  fun_prop

/-- Gaussian spatial smoothness is entirely independent of coefficient
regularity in time or at the terminal location. -/
theorem scalarGaussian_contDiff (m V : ℝ) :
    ContDiff ℝ ∞ (gaussianPDFReal m (Real.toNNReal V)) := by
  unfold gaussianPDFReal
  fun_prop

theorem scalarGaussianFirst_contDiff (m V : ℝ) :
    ContDiff ℝ ∞ (scalarGaussianFirst m V) := by
  unfold scalarGaussianFirst
  have hG := scalarGaussian_contDiff m V
  fun_prop

theorem scalarGaussianSecond_contDiff (m V : ℝ) :
    ContDiff ℝ ∞ (scalarGaussianSecond m V) := by
  unfold scalarGaussianSecond
  have hG := scalarGaussian_contDiff m V
  fun_prop

theorem scalarGaussianThird_contDiff (m V : ℝ) :
    ContDiff ℝ ∞ (scalarGaussianThird m V) := by
  unfold scalarGaussianThird
  have hG := scalarGaussian_contDiff m V
  fun_prop

theorem scalarGaussianFourth_contDiff (m V : ℝ) :
    ContDiff ℝ ∞ (scalarGaussianFourth m V) := by
  unfold scalarGaussianFourth
  have hG := scalarGaussian_contDiff m V
  fun_prop

theorem scalarTerminalFrozenGaussian_contDiff_source
    (a : ℝ × ℝ → ℝ) (s t y : ℝ) :
    ContDiff ℝ ∞ (fun x=>scalarTerminalFrozenGaussian a s t x y) :=
  scalarGaussian_contDiff _ _

/-- The actual time rate for a fixed terminal point is smooth in the source
coordinate, even when a is only Borel in time. -/
theorem scalarTerminalFrozenGaussian_rate_contDiff_source
    (a : ℝ × ℝ → ℝ) (s t y : ℝ) :
    ContDiff ℝ ∞ (fun x=>-a (s,y)/2*
      (scalarGaussianSecond (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x-
       scalarGaussianFirst (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x)) :=
  contDiff_const.mul ((scalarGaussianSecond_contDiff _ _).sub (scalarGaussianFirst_contDiff _ _))

end
end LSV
