import LSV.RealFourierExhaustion

open MeasureTheory Set Filter
open scoped ContDiff BigOperators
namespace LSV
noncomputable section

/-- Scalar tests see exactly the actual price marginal, with unnormalised
Lebesgue measure on both periods. -/
theorem TorusLSVData.price_test_pairing (d : TorusLSVData) (β : ℝ → ℝ) :
    densityTestPairing d.Lx d.Ly d.p (fun z => β z.1)=
      ∫ x in Icc 0 d.Lx, d.q x*β x := by
  unfold densityTestPairing rectIntegral TorusLSVData.q marginal
  congr 1
  funext x
  exact integral_mul_const (β x) (fun y => d.p (x,y))

namespace SmoothPeriodicScalarCurve

def scalarMoment (g : SmoothPeriodicScalarCurve) (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Icc 0 g.initial.Lx, g.q (t,x)*β x

theorem scalarMoment_smooth (g : SmoothPeriodicScalarCurve) (β : ℝ → ℝ)
    (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (g.scalarMoment β) :=
  smooth_parameterIntegral_Icc 0 g.initial.Lx _
    (g.smooth_q.mul (hβ.comp contDiff_snd))

/-- The temporal constant is derived from the scalar curve, before choosing
any grid, Fourier cutoff, penalty or joint trajectory. This is only the
fixed smooth auxiliary stage, not a time regularity assumption on the final
Borel coefficients. -/
theorem scalarMoment_lipschitz (g : SmoothPeriodicScalarCurve) (β : ℝ → ℝ)
    (hβ : ContDiff ℝ ∞ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc 0 g.T, ∀ v ∈ Icc 0 g.T,
      |g.scalarMoment β v-g.scalarMoment β u| ≤ C*|v-u| := by
  have hsm := g.scalarMoment_smooth β hβ
  have hder : ContDiff ℝ ∞ (deriv (g.scalarMoment β)) := hsm.deriv'
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hder.continuous.continuousOn : ContinuousOn (deriv (g.scalarMoment β)) (Icc 0 g.T))
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro u hu v hv
  have hd : ∀ t ∈ Icc 0 g.T, HasDerivWithinAt (g.scalarMoment β)
      (deriv (g.scalarMoment β) t) (Icc 0 g.T) t :=
    fun t _ => (hsm.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
  have hb : ∀ t ∈ Icc 0 g.T, ‖deriv (g.scalarMoment β) t‖ ≤ |B| :=
    fun t ht => (hB t ht).trans (le_abs_self B)
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 g.T) hu hv

/-- Every constructed joint state has exactly this scalar test moment. -/
theorem trajectory_scalar_pairing (g : SmoothPeriodicScalarCurve) (N : ℕ) (hN : 0 < N)
    (m : ℕ) (κ : ℝ) (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ)
    (β : ℝ → ℝ) (k : Fin (N+1)) :
    densityTestPairing g.initial.Lx g.initial.Ly (s.D k).p (fun z => β z.1)=
      g.scalarMoment β (g.time N k) := by
  have hprof := s.profile k
  have he := (s.D k).price_test_pairing β
  rw [hprof.1,hprof.2.1,hprof.2.2] at he
  exact he

/-- Scalar modes missing from the zero-factor-mean Fourier equations are
controlled by the exact marginal, rather than an assumed residual bound. -/
theorem trajectory_scalar_variation_uniform (g : SmoothPeriodicScalarCurve)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N (hN : 0 < N) m κ
      (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ),
      s.momentVariation (fun z => β z.1) ≤ g.T*C := by
  obtain ⟨C,hC,hLip⟩ := g.scalarMoment_lipschitz β hβ
  refine ⟨C,hC,?_⟩
  intro N hN m κ s
  have hb (i : Fin N) :
      |densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p (fun z => β z.1)-
       densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p (fun z => β z.1)| ≤
       g.tau N*C := by
    rw [g.trajectory_scalar_pairing N hN m κ s β i.succ,
      g.trajectory_scalar_pairing N hN m κ s β i.castSucc]
    have hl := hLip _ (g.time_mem N hN i.castSucc) _ (g.time_mem N hN i.succ)
    rw [g.time_step N i,abs_of_pos (g.tau_positive N hN)] at hl
    nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  change s.momentVariation (fun z => β z.1) ≤ (N:ℝ)*(g.tau N*C) at hs
  have ht := g.total_grid_time N hN
  nlinarith

theorem trajectory_scalar_time_translation_uniform (g : SmoothPeriodicScalarCurve)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N (hN : 0 < N) m κ
      (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ) h, 0 ≤ h →
      Integrable (fun t => s.momentInterpolant (fun z => β z.1) (t+h)-
        s.momentInterpolant (fun z => β z.1) t) volume ∧
      (∫ t, |s.momentInterpolant (fun z => β z.1) (t+h)-
        s.momentInterpolant (fun z => β z.1) t|) ≤ h*(g.T*C) := by
  obtain ⟨C,hC,hVar⟩ := g.trajectory_scalar_variation_uniform β hβ
  refine ⟨C,hC,?_⟩
  intro N hN m κ s h hh
  obtain ⟨hi,hb⟩ := s.momentInterpolant_time_translation (fun z => β z.1) h hh
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_left (hVar N hN m κ s) hh)⟩
end SmoothPeriodicScalarCurve
end
end LSV
