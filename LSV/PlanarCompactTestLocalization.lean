import LSV.PlanarBorelStoppedGenerator
import LSV.LocalizedCompactCertificate
import LSV.SpatialGaussianTestDuality

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section

/-- The concrete cutoff is identically one near the entire closed ball
of radius n; its transition starts beyond n+1 in each coordinate. -/
theorem spatialCutoffTest_eventuallyEq_on_closedBall (n:ℕ) (φ:ℝ×ℝ→ℝ)
    (z:ℝ×ℝ) (hz:‖z‖≤(n:ℝ)) : spatialCutoffTest n φ=ᶠ[𝓝 z] φ := by
  have hx : |z.1|<(n:ℝ)+1 := by
    have hh : |z.1|≤‖z‖ := norm_fst_le z
    linarith
  have hy : |z.2|<(n:ℝ)+1 := by
    have hh : |z.2|≤‖z‖ := norm_snd_le z
    linarith
  have ho : IsOpen {w:ℝ×ℝ | |w.1|<(n:ℝ)+1 ∧ |w.2|<(n:ℝ)+1} :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  filter_upwards [ho.mem_nhds ⟨hx,hy⟩] with w hw
  have hf (x:ℝ) (hx:|x|<(n:ℝ)+1) : coefficientFactorCutoff n x=1 := by
    apply (coefficientFactorCutoff n).one_of_mem_closedBall
    simpa [coefficientFactorCutoff,Real.dist_eq] using hx.le
  simp [spatialCutoffTest,spatialSmoothCutoff,hf _ hw.1,hf _ hw.2]

theorem planarPathExit_zero_of_initial_ge (T:ℝ) (hT:0≤T) (R:ℝ)
    (u:C(Icc (0:ℝ) T,ℝ×ℝ)) (hu:R≤‖u ⟨0,le_rfl,hT⟩‖) :
    planarPathExit T hT R u=⟨0,le_rfl,hT⟩ := by
  apply le_antisymm _ (show (⟨0,le_rfl,hT⟩:Icc (0:ℝ) T)≤planarPathExit T hT R u from
    (planarPathExit T hT R u).2.1)
  apply planarPathExit_le_of_not_alive
  intro ha
  have hh := (planarPathAlive_iff hT R ⟨0,le_rfl,hT⟩ u).mp ha ⟨0,le_rfl,hT⟩ le_rfl
  exact (not_lt.mpr hu) hh

/-- A continuous path starting inside cannot overshoot its exit radius. -/
theorem planarPathExit_stopped_norm_le (T:ℝ) (hT:0≤T) (R:ℝ)
    (u:C(Icc (0:ℝ) T,ℝ×ℝ)) (hu:‖u ⟨0,le_rfl,hT⟩‖<R) (t:Icc (0:ℝ) T) :
    ‖u (min t (planarPathExit T hT R u))‖≤R := by
  letI : Fact ((0:ℝ)≤T) := ⟨hT⟩
  have hinit : ‖planarStoppedPath (⊥:Icc (0:ℝ) T) u‖≤R := by
    apply (ContinuousMap.norm_le _ ((norm_nonneg _).trans hu.le)).mpr
    intro v
    simp only [planarStoppedPath_apply,min_eq_right bot_le]
    change ‖u ⟨0,le_rfl,hT⟩‖≤R
    exact hu.le
  have hstop := energyLevelStop_value_le (fun s (v:C(Icc (0:ℝ) T,ℝ×ℝ))=>‖planarStoppedPath s v‖)
    planarStoppedPath_norm_continuous R u hinit
  have hh := (planarStoppedPath (planarPathExit T hT R u) u).norm_coe_le_norm
    (min t (planarPathExit T hT R u))
  simp only [planarStoppedPath_apply,min_eq_left (min_le_right _ _)] at hh
  exact hh.trans hstop

namespace PlanarCoefficientField

theorem generator_eq_of_eventuallyEq (c:PlanarCoefficientField)
    (φ ψ:ℝ×ℝ→ℝ) (w:ℝ×(ℝ×ℝ)) (he:φ=ᶠ[𝓝 w.2]ψ) :
    c.generator φ w=c.generator ψ w := by
  rw [c.generator_formula,c.generator_formula]
  rw [(partialX_eventuallyEq he).eq_of_nhds,(partialY_eventuallyEq he).eq_of_nhds,
    (partialX_eventuallyEq (partialX_eventuallyEq he)).eq_of_nhds,
    (partialY_eventuallyEq (partialX_eventuallyEq he)).eq_of_nhds,
    (partialY_eventuallyEq (partialY_eventuallyEq he)).eq_of_nhds]

/-- Equality near the closed exit ball identifies the actual stopped
compensations, pathwise. Initial points outside the ball give exit zero,
so no moment of the initial value of the unbounded test is required. -/
theorem stoppedGeneratorCompensated_eq_of_local_agreement (c:PlanarCoefficientField)
    (T:ℝ) (hT:0≤T) (R:ℝ) (φ ψ:ℝ×ℝ→ℝ)
    (he:∀z:ℝ×ℝ,‖z‖≤R→φ=ᶠ[𝓝 z]ψ)
    (t:Icc (0:ℝ) T) (u:C(Icc (0:ℝ) T,ℝ×ℝ)) :
    c.pathGeneratorCompensated φ T hT (min t (planarPathExit T hT R u)) u=
      c.pathGeneratorCompensated ψ T hT (min t (planarPathExit T hT R u)) u := by
  by_cases h0:‖u ⟨0,le_rfl,hT⟩‖<R
  · have hv := (he _ (planarPathExit_stopped_norm_le T hT R u h0 t)).eq_of_nhds
    have hv0 := (he _ h0.le).eq_of_nhds
    have hp : planarPathCoefficientIntegral (c.generator φ) T hT (min t (planarPathExit T hT R u)) u=
        planarPathCoefficientIntegral (c.generator ψ) T hT (min t (planarPathExit T hT R u)) u := by
      rw [←planarKilledOccupation_path_primitive T hT R t (c.generator φ) u,
        ←planarKilledOccupation_path_primitive T hT R t (c.generator ψ) u]
      apply integral_congr_ae
      apply ae_of_all
      intro s
      by_cases ha:PlanarPathAlive R (scalarTimeClamp T hT s) u
      · simp only [indicator_of_mem (show u∈{v | PlanarPathAlive R (scalarTimeClamp T hT s) v} from ha)]
        apply c.generator_eq_of_eventuallyEq
        exact he _ (((planarPathAlive_iff hT R _ u).mp ha _ le_rfl).le)
      · simp only [indicator_of_notMem (show u∉{v | PlanarPathAlive R (scalarTimeClamp T hT s) v} from ha)]
    have hcoe (a b:Icc (0:ℝ) T) : ((min a b:Icc (0:ℝ) T):ℝ)=min (a:ℝ) (b:ℝ) := by
      rcases le_total a b with hab|hba
      · rw [min_eq_left hab,min_eq_left (show (a:ℝ)≤(b:ℝ) from hab)]
      · rw [min_eq_right hba,min_eq_right (show (b:ℝ)≤(a:ℝ) from hba)]
    simp only [pathGeneratorCompensated,hv,hv0,hcoe,hp]
  · have hτ := planarPathExit_zero_of_initial_ge T hT R u (le_of_not_gt h0)
    have hmin : min t (planarPathExit T hT R u)=(⟨0,le_rfl,hT⟩:Icc (0:ℝ) T) := by
      rw [hτ,min_eq_right (show (⟨0,le_rfl,hT⟩:Icc (0:ℝ) T)≤t from t.2.1)]
    rw [hmin,c.pathGeneratorCompensated_zero,c.pathGeneratorCompensated_zero]

end PlanarCoefficientField
namespace OriginalLSVCoefficientValues

/-- The compact occupation budgets also give almost-sure time continuity
of the localized compensation of every smooth test. -/
theorem planar_smooth_generator_stopped_continuous_of_compact_budgets
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) (c:PlanarCoefficientField)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hi:∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→HasCompactSupport ψ→
      Integrable (c.generator ψ) ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (n:ℕ) :
    ∀ᵐu∂(P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)),Continuous
      (fun t=>c.pathGeneratorCompensated φ d.T hT.le
        (min t (planarPathExit d.T hT.le (n:ℝ) u)) u) := by
  let ψ:=spatialCutoffTest n φ
  have hψ:=spatialCutoffTest_smooth n φ hφ
  have hcψ:=spatialCutoffTest_compact n φ
  filter_upwards [c.pathGeneratorCompensated_continuous_time_of_occupation ψ hψ d.T hT.le P (hi ψ hψ hcψ)] with u hu
  have he : (fun t=>c.pathGeneratorCompensated φ d.T hT.le
      (min t (planarPathExit d.T hT.le (n:ℝ) u)) u)=
      (fun t=>c.pathGeneratorCompensated ψ d.T hT.le
        (min t (planarPathExit d.T hT.le (n:ℝ) u)) u) := by
    funext t
    exact (c.stoppedGeneratorCompensated_eq_of_local_agreement d.T hT.le (n:ℝ) ψ φ
      (spatialCutoffTest_eventuallyEq_on_closedBall n φ) t u).symm
  rw [he]
  exact hu.comp (continuous_id.min continuous_const)

/-- Compact smooth generator martingales and their occupation budgets
give actual stopped martingales for every smooth test, with no global
growth condition on that test. -/
theorem planar_smooth_generator_stopped_martingale_of_compact_tests
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) (c:PlanarCoefficientField)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hi:∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→HasCompactSupport ψ→
      Integrable (c.generator ψ) ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (hM:∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→HasCompactSupport ψ→
      Martingale (c.pathGeneratorCompensated ψ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))
    (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (n:ℕ) :
    Martingale (fun t u=>c.pathGeneratorCompensated φ d.T hT.le
      (min t (planarPathExit d.T hT.le (n:ℝ) u)) u)
      (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
        (planarNaturalPathFiltration d.T)) (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) := by
  let ψ := spatialCutoffTest n φ
  have hψ := spatialCutoffTest_smooth n φ hφ
  have hcψ := spatialCutoffTest_compact n φ
  have hS := d.planar_borel_generator_stopped_martingale hT c ψ hψ P
    (hi ψ hψ hcψ) (hM ψ hψ hcψ) (n:ℝ)
  have he : (fun t u=>c.pathGeneratorCompensated ψ d.T hT.le
      (min t (planarPathExit d.T hT.le (n:ℝ) u)) u)=
      (fun t u=>c.pathGeneratorCompensated φ d.T hT.le
        (min t (planarPathExit d.T hT.le (n:ℝ) u)) u) := by
    funext t u
    exact c.stoppedGeneratorCompensated_eq_of_local_agreement d.T hT.le (n:ℝ) ψ φ
      (spatialCutoffTest_eventuallyEq_on_closedBall n φ) t u
  rwa [he] at hS

/-- The concrete exit sequence exhausts every continuous path. Thus the
compact-test martingale problem implies local generator martingales for
all smooth tests, including coordinate and quadratic polynomials. -/
theorem planar_smooth_generator_local_martingale_of_compact_tests
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) (c:PlanarCoefficientField)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hi:∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→HasCompactSupport ψ→
      Integrable (c.generator ψ) ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (hM:∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→HasCompactSupport ψ→
      Martingale (c.pathGeneratorCompensated ψ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))
    (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) :
    letI : Fact ((0:ℝ)≤d.T) := ⟨hT.le⟩
    ProbabilityTheory.Locally (fun X=>Martingale X
      (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
        (planarNaturalPathFiltration d.T)) (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))
      (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
        (planarNaturalPathFiltration d.T)) (c.pathGeneratorCompensated φ d.T hT.le)
          (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) := by
  letI : Fact ((0:ℝ)≤d.T) := ⟨hT.le⟩
  let σ := fun (n:ℕ)=>planarPathExit d.T hT.le (n+1:ℝ)
  apply d.locally_martingale_of_compact_stops hT.le (P:Measure _)
    (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
      (planarNaturalPathFiltration d.T)) _
    (ae_of_all _ (fun u=>c.pathGeneratorCompensated_zero φ d.T hT.le u)) σ
  · intro n t
    exact le_relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T) t _
      (planarPathExit_isStoppingTime d.T hT.le (n+1:ℝ) t)
  · apply ae_of_all
    intro u i j hij
    exact energyLevelStop_mono_level (fun s (v:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>‖planarStoppedPath s v‖) u
      (by exact_mod_cast Nat.succ_le_succ hij)
  · apply ae_of_all
    intro u
    obtain ⟨N,hN⟩ := energyLevelStop_exhausts
      (fun s (v:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>‖planarStoppedPath s v‖)
        planarStoppedPath_norm_monotone u
    exact ⟨N,fun n hn=>congrArg Subtype.val (hN n hn)⟩
  · intro n
    simpa only [Nat.cast_add,Nat.cast_one] using
      d.planar_smooth_generator_stopped_martingale_of_compact_tests hT c P hi hM φ hφ (n+1)

end OriginalLSVCoefficientValues
end
end LSV
