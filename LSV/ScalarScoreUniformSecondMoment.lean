import LSV.ScalarCurveScoreEvolution
import LSV.RiccatiUniformEntry

open MeasureTheory Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An explicit universal constant for the second score moment. -/
def scalarScoreSecondConstant (amin K : ℝ) : ℝ :=
  2*Real.exp (2*(amin/2)*(1+(K^2/amin)/(amin/2))+K^2/amin)/(amin/2)

theorem scalarScoreSecondConstant_positive (amin K : ℝ) (hm : 0<amin) :
    0<scalarScoreSecondConstant amin K := by unfold scalarScoreSecondConstant; positivity

namespace SmoothPeriodicScalarCurve

/-- Continuity up to both time endpoints. Clamping the time argument is used
only in this continuity proof; no positivity outside [0,T] is imposed on q. -/
theorem scoreMoment_continuousOn (g : SmoothPeriodicScalarCurve) (n : ℕ) :
    ContinuousOn (g.scoreMoment n) (Icc 0 g.T) := by
  let c := fun s : ℝ => max 0 (min g.T s)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcm (s : ℝ) : c s∈Icc 0 g.T :=
    ⟨le_max_left _ _,max_le g.positive_T.le (min_le_left _ _)⟩
  let F := fun z : ℝ × ℝ =>
    g.q (c z.1,z.2)*(scalarTimeScore g.q (c z.1,z.2))^(2*n+2)
  have hmap : Continuous (fun z : ℝ × ℝ => (c z.1,z.2)) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  have hq := g.smooth_q.continuous.comp hmap
  have hS : Continuous (fun z : ℝ × ℝ => scalarTimeScore g.q (c z.1,z.2)) :=
    ((smooth_partialY g.q g.smooth_q).continuous.comp hmap).div hq
      (fun z => (g.positive_q (c z.1) (hcm _) z.2).ne')
  have hF : Continuous F := hq.mul (hS.pow _)
  have hi : Continuous (fun t => ∫ x in Icc 0 g.initial.Lx, F (t,x)) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  apply hi.continuousOn.congr
  intro t ht
  have hct : c t=t := by dsimp [c]; rw [min_eq_right ht.2,max_eq_right ht.1]
  simp only [F,hct,scoreMoment,scalarEvenScoreMoment]

/-- First genuine period-independent score bound for an existing scalar
curve. Neither its initial score nor a lower bound on its density enters
the constant. Existence of the scalar curve is a separate obligation. -/
theorem score_second_moment_uniform_interior (g : SmoothPeriodicScalarCurve) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 g.T, ∀ x, amin≤g.a (t,x))
    (hder : ∀ t∈Icc 0 g.T, ∀ x,
      |deriv (fun y => g.a (t,y)) x|+|deriv (deriv (fun y => g.a (t,y))) x|≤K)
    (t : ℝ) (ht : t∈Ioo 0 g.T) :
    g.scoreMoment 0 t≤scalarScoreSecondConstant amin K*(1+1/t) := by
  apply riccati_uniform_entry (g.scoreMoment 0) g.T (amin/2) (K^2/amin)
    (by positivity) (by positivity)
    (fun s hs => (g.scoreMoment_hasDerivAt 0 s hs).differentiableAt)
    (fun s hs => g.scoreMoment_nonnegative 0 s ⟨hs.1.le,hs.2.le⟩)
    (fun s hs => g.scoreMoment_riccati amin K hm hK ha hder s hs) t ht

/-- The same estimate includes the terminal time by continuity. -/
theorem score_second_moment_uniform (g : SmoothPeriodicScalarCurve) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 g.T, ∀ x, amin≤g.a (t,x))
    (hder : ∀ t∈Icc 0 g.T, ∀ x,
      |deriv (fun y => g.a (t,y)) x|+|deriv (deriv (fun y => g.a (t,y))) x|≤K)
    (t : ℝ) (ht : t∈Ioc 0 g.T) :
    g.scoreMoment 0 t≤scalarScoreSecondConstant amin K*(1+1/t) := by
  apply ContinuousWithinAt.closure_le (s := Ioo 0 g.T)
    (by rw [closure_Ioo g.positive_T.ne]; exact ⟨ht.1.le,ht.2⟩)
    (((g.scoreMoment_continuousOn 0) t ⟨ht.1.le,ht.2⟩).mono Ioo_subset_Icc_self)
  · exact (continuousAt_const.mul
      (continuousAt_const.add (continuousAt_const.div continuousAt_id ht.1.ne'))).continuousWithinAt
  · intro s hs
    exact g.score_second_moment_uniform_interior amin K hm hK ha hder s hs

end SmoothPeriodicScalarCurve
end
end LSV
