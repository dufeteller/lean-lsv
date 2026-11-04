import LSV.JoinedCoefficientApproximation

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Global bounds for the two actual derivatives of the periodic lift.
Weak derivatives of the original coefficient are bounded only almost
everywhere. No derivative of a shrinking kernel enters the constants. -/
theorem joinedCoefficientApproximation_uniform_two_derivatives
    (f D DD : ℝ × ℝ → ℝ) (hm : Measurable f) (hDm : Measurable D) (hDDm : Measurable DD)
    (hw : HasWeakDirectionalDerivative f D (0,1))
    (hww : HasWeakDirectionalDerivative D DD (0,1))
    (c B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hb : ∀ z, |f z| ≤ B)
    (hD : ∀ᵐ z ∂volume, |D z| ≤ K) (hDD : ∀ᵐ z ∂volume, |DD z| ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n t y,
      |deriv (fun s => joinedCoefficientApproximation n f c (t,s)) y|+
        |deriv (deriv (fun s => joinedCoefficientApproximation n f c (t,s))) y| ≤ C := by
  obtain ⟨C₁,hC₁,hcut₁⟩ := coefficientFactorCutoff_uniform_derivative_bound
  obtain ⟨C₂,hC₂,hcut₂⟩ := coefficientFactorCutoff_uniform_second_derivative_bound
  let C := C₁*(B+|c|)+K+(C₂*(B+|c|)+2*C₁*K+K)
  have hcenter : ∀ n t y, |y| ≤ driftTorusRadius n →
      |deriv (fun s => joinedCoefficientApproximation n f c (t,s)) y|+
        |deriv (deriv (fun s => joinedCoefficientApproximation n f c (t,s))) y| ≤ C := by
    intro n t y hy
    have hmoll : |lsvMollify n f (t,y)-c| ≤ B+|c| :=
      (abs_sub (lsvMollify n f (t,y)) c).trans
        (add_le_add (lsvMollify_bounded n f hm B hb (t,y)) le_rfl)
    have hmd := lsvMollify_ae_bounded n D hDm K hK hD (t,y)
    have hmdd := lsvMollify_ae_bounded n DD hDDm K hK hDD (t,y)
    have hχ : |coefficientFactorCutoff n y| ≤ 1 := by
      rw [abs_of_nonneg (coefficientFactorCutoff n).nonneg]
      exact (coefficientFactorCutoff n).le_one
    have hb₁ : |deriv (fun s => joinedCoefficientApproximation n f c (t,s)) y| ≤ C₁*(B+|c|)+K := by
      rw [joinedCoefficientApproximation_derivative f D hw n c t y hy]
      calc
        _ ≤ |deriv (coefficientFactorCutoff n) y| * |lsvMollify n f (t,y)-c|+
            |coefficientFactorCutoff n y| * |lsvMollify n D (t,y)| := by
          simpa only [abs_mul] using abs_add_le
            (deriv (coefficientFactorCutoff n) y*(lsvMollify n f (t,y)-c))
            (coefficientFactorCutoff n y*lsvMollify n D (t,y))
        _ ≤ C₁*(B+|c|)+1*K := by gcongr; exact hcut₁ n y
        _ = _ := by ring
    have hb₂ : |deriv (deriv (fun s => joinedCoefficientApproximation n f c (t,s))) y| ≤
        C₂*(B+|c|)+2*C₁*K+K := by
      rw [joinedCoefficientApproximation_second_derivative f D DD hw hww n c t y hy]
      calc
        _ ≤ |deriv (deriv (coefficientFactorCutoff n)) y*(lsvMollify n f (t,y)-c)+
            2*deriv (coefficientFactorCutoff n) y*lsvMollify n D (t,y)|+
            |coefficientFactorCutoff n y*lsvMollify n DD (t,y)| := abs_add_le _ _
        _ ≤ |deriv (deriv (coefficientFactorCutoff n)) y*(lsvMollify n f (t,y)-c)|+
            |2*deriv (coefficientFactorCutoff n) y*lsvMollify n D (t,y)|+
            |coefficientFactorCutoff n y*lsvMollify n DD (t,y)| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ = |deriv (deriv (coefficientFactorCutoff n)) y| * |lsvMollify n f (t,y)-c|+
            2*|deriv (coefficientFactorCutoff n) y| * |lsvMollify n D (t,y)|+
            |coefficientFactorCutoff n y| * |lsvMollify n DD (t,y)| := by
          simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        _ ≤ C₂*(B+|c|)+2*C₁*K+1*K := by gcongr <;> first | exact hcut₂ n y | exact hcut₁ n y
        _ = _ := by ring
    exact add_le_add hb₁ hb₂
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n t y
  let F := fun s => joinedCoefficientApproximation n f c (t,s)
  have hs : ContDiff ℝ ∞ F :=
    (joinedCoefficientApproximation_smooth n f c hw.1).comp (contDiff_const.prodMk contDiff_id)
  have hds : ContDiff ℝ ∞ (deriv F) := hs.deriv'
  have hp := joinedCoefficientApproximation_periodic n f c t
  have hp₁ := derivative_periodic F (deriv F) _ hp
    (fun s => (hs.differentiable (by simp) s).hasDerivAt)
  have hp₂ := derivative_periodic (deriv F) (deriv (deriv F)) _ hp₁
    (fun s => (hds.differentiable (by simp) s).hasDerivAt)
  have hpE : Function.Periodic (fun s => |deriv F s|+|deriv (deriv F) s|)
      (2*driftTorusRadius n) := by
    intro s
    dsimp only
    rw [hp₁ s,hp₂ s]
  obtain ⟨s,hs,-,heq⟩ := periodic_value_centered _ (driftTorusRadius_pos n) _ hpE y
  change |deriv F y|+|deriv (deriv F) y| ≤ C
  rw [heq]
  exact hcenter n t s hs

/-- Both derivatives converge to the original weak derivatives along the
same full approximation sequence. Cutoff derivatives vanish eventually
on every fixed spatial point. -/
theorem joinedCoefficientApproximation_two_derivatives_ae_tendsto
    (f D DD : ℝ × ℝ → ℝ)
    (hw : HasWeakDirectionalDerivative f D (0,1))
    (hww : HasWeakDirectionalDerivative D DD (0,1)) (c : ℝ) :
    ∀ᵐ z ∂volume,
      Tendsto (fun n => deriv (fun s => joinedCoefficientApproximation n f c (z.1,s)) z.2)
        atTop (𝓝 (D z)) ∧
      Tendsto (fun n => deriv (deriv (fun s => joinedCoefficientApproximation n f c (z.1,s))) z.2)
        atTop (𝓝 (DD z)) := by
  filter_upwards [lsvMollify_local_ae_tendsto D hw.2.1,
    lsvMollify_local_ae_tendsto DD hww.2.1] with z hz hzz
  have heq : ∀ᶠ n : ℕ in atTop,
      deriv (fun s => joinedCoefficientApproximation n f c (z.1,s)) z.2 = lsvMollify n D z ∧
      deriv (deriv (fun s => joinedCoefficientApproximation n f c (z.1,s))) z.2 = lsvMollify n DD z := by
    have hn : ∀ᶠ n : ℕ in atTop, |z.2| ≤ (n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |z.2|)
    filter_upwards [hn] with n hn
    have hy : |z.2| ≤ driftTorusRadius n := by
      unfold driftTorusRadius
      have := Nat.cast_nonneg (α:=ℝ) n
      linarith
    have hball : z.2 ∈ Metric.ball 0 (coefficientFactorCutoff n).rIn := by
      simp only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,coefficientFactorCutoff]
      linarith
    have hχlocal := (coefficientFactorCutoff n).eventuallyEq_one_of_mem_ball hball
    have hχ : coefficientFactorCutoff n z.2=1 := hχlocal.eq_of_nhds
    have hdχ : deriv (coefficientFactorCutoff n) z.2=0 := by
      simpa only [Pi.one_def,deriv_const] using hχlocal.deriv_eq
    have hddχ : deriv (deriv (coefficientFactorCutoff n)) z.2=0 := by
      simpa using hχlocal.deriv.deriv_eq
    rw [joinedCoefficientApproximation_derivative f D hw n c z.1 z.2 hy,
      joinedCoefficientApproximation_second_derivative f D DD hw hww n c z.1 z.2 hy]
    simp only [hχ,hdχ,hddχ,zero_mul,one_mul,zero_add,mul_zero]
    exact ⟨trivial,trivial⟩
  exact ⟨hz.congr' (heq.mono fun _ h => h.1.symm),hzz.congr' (heq.mono fun _ h => h.2.symm)⟩

end
end LSV
