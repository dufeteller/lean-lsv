import LSV.ScalarMomentTimeControl
import LSV.Classical.TrajectoryMomentInterpolant

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarCurve

def scalarMoment (g : ClassicalPeriodicScalarCurve) (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Icc 0 g.initial.Lx, g.q (t,x)*β x

/-- Time control follows from the constructed within-interval PDE, without
any differentiability of the clamped density outside the physical interval. -/
theorem scalarMoment_lipschitz (g : ClassicalPeriodicScalarCurve) (β : ℝ → ℝ)
    (hβ : ContDiff ℝ ∞ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc 0 g.T, ∀ v ∈ Icc 0 g.T,
      |g.scalarMoment β v-g.scalarMoment β u| ≤ C* |v-u| := by
  let F := fun z => (scalarProductJet g.a g.density.jet 2 z+
    scalarProductJet g.a g.density.jet 1 z)/2
  have hc : Continuous F := ((g.density.fluxJet_continuous 2).add
    (g.density.fluxJet_continuous 1)).div_const 2
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn F (Icc 0 g.T ×ˢ Icc 0 g.initial.Lx))
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hβ.continuous.continuousOn : ContinuousOn β (Icc 0 g.initial.Lx))
  refine ⟨g.initial.Lx* |B| * |A|,mul_nonneg (mul_nonneg g.initial.hLx.le (abs_nonneg _)) (abs_nonneg _),?_⟩
  intro u hu v hv
  have hb (x : ℝ) (hx : x∈Icc 0 g.initial.Lx) :
      |g.q (v,x)-g.q (u,x)|≤|B| * |v-u| := by
    have hd (t : ℝ) (ht : t∈Icc 0 g.T) := g.density.time_equation 0 t ht x
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun t ht => (hB (t,x) ⟨ht,hx⟩).trans (le_abs_self B)) (convex_Icc 0 g.T) hu hv
    exact hh
  have hi (t : ℝ) : IntegrableOn (fun x => g.q (t,x)*β x) (Icc 0 g.initial.Lx) :=
    ((g.continuous_q.comp (continuous_const.prodMk continuous_id)).mul hβ.continuous).integrableOn_Icc
  unfold scalarMoment
  rw [← integral_sub (hi v) (hi u)]
  have hf : IntegrableOn (fun x => |g.q (v,x)*β x-g.q (u,x)*β x|) (Icc 0 g.initial.Lx) :=
    ((hi v).sub (hi u)).abs
  calc
    _ ≤ ∫ x in Icc 0 g.initial.Lx, |g.q (v,x)*β x-g.q (u,x)*β x| := abs_integral_le_integral_abs
    _ ≤ ∫ _x in Icc 0 g.initial.Lx, |B| * |v-u| * |A| := by
      have hconst : Integrable (fun _x : ℝ => |B| * |v-u| * |A|)
          (volume.restrict (Icc 0 g.initial.Lx)) := continuous_const.integrableOn_Icc
      apply integral_mono_ae hf hconst
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (hb x hx) ((hA x hx).trans (le_abs_self A)) (abs_nonneg _) (by positivity)
    _ = (g.initial.Lx* |B| * |A|)* |v-u| := by
      simp [integral_const,Real.volume_Icc, g.initial.hLx.le]
      ring

/-- Every constructed joint state has exactly this scalar test moment. -/
theorem trajectory_scalar_pairing (g : ClassicalPeriodicScalarCurve) (N : ℕ) (hN : 0 < N)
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
theorem trajectory_scalar_variation_uniform (g : ClassicalPeriodicScalarCurve)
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

theorem trajectory_scalar_time_translation_uniform (g : ClassicalPeriodicScalarCurve)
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
end ClassicalPeriodicScalarCurve
end
end LSV
