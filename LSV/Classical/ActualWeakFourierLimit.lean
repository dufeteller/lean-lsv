import LSV.ActualWeakFourierLimit
import LSV.Classical.ActualGeneratorKernelLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Continuous density tests converge on exactly the subsequence already
used to identify all nonlinear fluxes. -/
theorem actual_density_test_pairing_tendsto (L : S.StrongDensityLimit)
    (γ : ℝ → ℝ) (hγ : Continuous γ) (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) :
    (∀ n, Integrable (fun w : (ℝ × ℝ) × ℝ =>
      γ w.1.1 * φ (w.1.2,w.2) * S.associatedDensity (L.index n) w)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly)) ∧
    Integrable (fun w : (ℝ × ℝ) × ℝ =>
      γ w.1.1 * φ (w.1.2,w.2) * g.limitAssociatedDensity L.density w)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ,
      γ w.1.1 * φ (w.1.2,w.2) * S.associatedDensity (L.index n) w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop
      (𝓝 (∫ w : (ℝ × ℝ) × ℝ,
        γ w.1.1 * φ (w.1.2,w.2) * g.limitAssociatedDensity L.density w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)) := by
  exact g.active_continuous_pairing_tendsto (fun w => γ w.1 * φ w.2)
    ((hγ.comp continuous_fst).mul (hφ.comp continuous_snd))
    (fun n => S.associatedDensity (L.index n)) (g.limitAssociatedDensity L.density)
    (fun n => active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _
      (S.density_integrable (L.index n)))
    (active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _ (L1.integrable_coeFn L.density))
    (active_cylinder_L1_tendsto g.T g.initial.Lx g.initial.Ly
      (fun n => S.density (L.index n)) L.density
      (fun n => S.density_integrable (L.index n)) (L1.integrable_coeFn L.density)
      (S.density_limit_L1_integral L.index L.density L.strong))

/-- The actual time derivative pairing is the same cylinder integral, not
a new moment sequence with an independently assumed limit. -/
theorem actual_density_time_integral_identification (n : ℕ)
    (γ : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ)
    (hi : Integrable (fun w : (ℝ × ℝ) × ℝ =>
      γ w.1.1 * φ (w.1.2,w.2) * S.associatedDensity n w)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly)) :
    (∫ w : (ℝ × ℝ) × ℝ, γ w.1.1 * φ (w.1.2,w.2) * S.associatedDensity n w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) =
    ∫ t, γ t * finiteCellStep (g.tau (n+1))
      (fun i => densityTestPairing g.initial.Lx g.initial.Ly
        ((S.trajectory n).D i.succ).p φ) t := by
  let s := S.trajectory n
  have hslice (t : ℝ) : Continuous (fun z : ℝ × ℝ => γ t * φ z * s.gridDensity t z) :=
    (continuous_const.mul hφ).mul (s.gridDensity_smooth_slice t).continuous
  have he := active_joint_integral_as_time_rectangle g.T g.initial.Lx g.initial.Ly
    (fun w => γ w.1 * φ w.2 * s.gridDensity w.1 w.2) hslice hi
  have hm (t : ℝ) : rectIntegral g.initial.Lx g.initial.Ly
      (fun x y => γ t * φ (x,y) * s.gridDensity t (x,y)) =
      γ t * finiteCellStep (g.tau (n+1))
        (fun i => densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ) t := by
    have hf := s.gridDensity_functional
      (fun p => densityTestPairing g.initial.Lx g.initial.Ly p φ)
      (by simp [densityTestPairing,rectIntegral]) t
    change densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) φ =
      finiteCellStep (g.tau (n+1))
        (fun i => densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ) t at hf
    rw [← hf]
    unfold densityTestPairing
    rw [← rectIntegral_const_mul]
    congr 1
    funext x y
    ring
  change (∫ w : (ℝ × ℝ) × ℝ, γ w.1.1 * φ (w.1.2,w.2) * S.associatedDensity n w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) = _ at he
  rw [he]
  simp_rw [hm]
  apply time_integral_restrict_eq_full
  intro t ht
  have ht' : t ∉ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rwa [g.total_grid_time _ (Nat.succ_pos n)]
  rw [finiteCellStep_outside (g.tau (n+1)) (g.tau_positive _ (Nat.succ_pos n)).le _ t ht']
  simp

/-- The actual generator's scalar time integral equals its already verified
space-time weak-kernel integral, with periodic integration by parts. -/
theorem actual_generator_time_integral_identification (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (β : ℝ → ℝ) (hβ : Continuous β)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly) (n : ℕ) :
    (∫ w : (ℝ × ℝ) × ℝ, S.associatedGeneratorKernel (L.index n) β φ w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) =
      ∫ t, β t * S.temporalGenerator (L.index n) φ t := by
  let s := S.trajectory (L.index n)
  have hi := (S.actual_generator_pairing_tendsto hg L β hβ φ hφ).1 n
  have he : S.associatedGeneratorKernel (L.index n) β φ =ᵐ[
      activeJointMeasure g.T g.initial.Lx g.initial.Ly]
      (fun w : (ℝ × ℝ) × ℝ => β w.1.1*s.gridWeakGeneratorKernel φ w.1.1 (w.1.2,w.2)) := by
    filter_upwards [active_joint_ae_cylinder g.T g.initial.Lx g.initial.Ly] with w hw
    exact S.associated_generator_kernel_equals_finite (L.index n) β φ w hw.1
  have hi' := hi.congr he
  rw [integral_congr_ae he]
  rw [active_joint_integral_as_time_rectangle g.T g.initial.Lx g.initial.Ly
    (fun w => β w.1*s.gridWeakGeneratorKernel φ w.1 w.2)
    (fun t => (s.gridWeakGeneratorKernel_continuous_slice φ hφ t).const_mul (β t)) hi']
  have hm (t : ℝ) : rectIntegral g.initial.Lx g.initial.Ly
      (fun x y => β t*s.gridWeakGeneratorKernel φ t (x,y)) =
      β t*S.temporalGenerator (L.index n) φ t := by
    rw [rectIntegral_const_mul]
    congr 1
    exact s.gridWeakGeneratorKernel_moment φ hφ hpφ t
  simp_rw [hm]
  apply time_integral_restrict_eq_full
  intro t ht
  have ht' : t ∉ Ioc 0 (((L.index n+1:ℕ):ℝ)*g.tau (L.index n+1)) := by
    rwa [g.total_grid_time _ (Nat.succ_pos (L.index n))]
  unfold temporalGenerator
  rw [finiteCellStep_outside (g.tau (L.index n+1))
    (g.tau_positive _ (Nat.succ_pos (L.index n))).le _ t ht']
  simp

/-- Transfer a proved actual temporal residual limit to the same constructed
nonlinear density/flux limit. Integrability and both integral identifications
are derived internally; applications below discharge the residual premise. -/
theorem actual_weak_identity_of_residual (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (β β' : ℝ → ℝ) (hβ : Continuous β) (hβ' : Continuous β')
    (hz : Tendsto (fun n => S.temporalWeakResidual n β β' φ) atTop (𝓝 0)) :
    (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1 * φ (w.1.2,w.2) *
      g.limitAssociatedDensity L.density w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    (∫ w, g.limitGeneratorKernel L.density β φ w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ = 0 := by
  have hd := S.actual_density_test_pairing_tendsto L β' hβ' φ hφ.continuous
  have hG := S.actual_generator_pairing_tendsto hg L β hβ φ hφ
  have hlim := (hd.2.2.add hG.2.2).add_const
    (β 0*densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ)
  have he n :
      ((∫ w : (ℝ × ℝ) × ℝ, β' w.1.1 * φ (w.1.2,w.2) *
        S.associatedDensity (L.index n) w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
      (∫ w, S.associatedGeneratorKernel (L.index n) β φ w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)) +
      β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ =
      S.temporalWeakResidual (L.index n) β β' φ := by
    rw [S.actual_density_time_integral_identification (L.index n) β' φ hφ.continuous (hd.1 n),
      S.actual_generator_time_integral_identification hg L β hβ φ hφ hpφ n]
    rfl
  simp_rw [he] at hlim
  exact tendsto_nhds_unique hlim (hz.comp L.strict_index.tendsto_atTop)

/-- Genuine limiting weak identity, INCLUDING the original smooth initial
joint density, on each spatial test eventually present in the solved spaces.
Both limiting integrals use the SAME constructed density and conditional fluxes. -/
theorem actual_weak_identity_on_exhausted_test (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (hspan : ∀ᶠ n : ℕ in atTop, φ ∈ finiteEntropySpan
      ((g.toScalarGrid (n+1) (Nat.succ_pos n)).generators n))
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hderiv : ∀ t, HasDerivAt β (β' t) t)
    (hterminal : β g.T = 0) :
    (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1 * φ (w.1.2,w.2) *
      g.limitAssociatedDensity L.density w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    (∫ w, g.limitGeneratorKernel L.density β φ w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ = 0 := by
  exact S.actual_weak_identity_of_residual hg L φ hφ hpφ β β' hβ.continuous hβ'
    (S.actual_temporal_weak_residual_tendsto hg φ hφ hpφ hspan
      β β' K hβ hβ' hderiv hterminal)

/-- Every non-scalar Fourier mode satisfies the true limiting weak equation;
there is no remaining assumption of a vanishing residual or a limiting PDE. -/
theorem actual_weak_identity_non_scalar_fourier (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (nx ny : ℤ) (hny : ny ≠ 0) (sine : Bool)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hderiv : ∀ t, HasDerivAt β (β' t) t)
    (hterminal : β g.T = 0) :
    (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1 *
      realFourierMode g.initial.Lx g.initial.Ly nx ny sine (w.1.2,w.2) *
      g.limitAssociatedDensity L.density w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    (∫ w, g.limitGeneratorKernel L.density β
      (realFourierMode g.initial.Lx g.initial.Ly nx ny sine) w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p
      (realFourierMode g.initial.Lx g.initial.Ly nx ny sine) = 0 := by
  have hp := realFourierMode_profile g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy nx ny hny sine
  exact S.actual_weak_identity_on_exhausted_test hg L _ hp.1 hp.2.1
    (realFourierMode_eventually_mem g.initial.Lx g.initial.Ly nx ny hny sine)
    β β' K hβ hβ' hderiv hterminal

end ClassicalSelectedFiniteDensitySequence
end
end LSV
