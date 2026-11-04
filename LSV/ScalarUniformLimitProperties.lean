import LSV.ScalarContinuousJetLimit

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- Matching periodic endpoint values pass to each continuous jet limit. -/
theorem uniformScalarJet_endpoints (d : SmoothPeriodicScalarInput) (n : ℕ)
    (σ : ℕ → ℕ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) f atTop)
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    f (⟨t,ht⟩,⟨d.L,⟨d.hL.le,le_rfl⟩⟩)=f (⟨t,ht⟩,⟨0,⟨le_rfl,d.hL.le⟩⟩) := by
  have h₁ := hlim.tendsto_at (⟨t,ht⟩,⟨d.L,⟨d.hL.le,le_rfl⟩⟩)
  have h₀ := hlim.tendsto_at (⟨t,ht⟩,⟨0,⟨le_rfl,d.hL.le⟩⟩)
  have he (m : ℕ) :
      d.compactSmoothedJet n (σ m) (⟨t,ht⟩,⟨d.L,⟨d.hL.le,le_rfl⟩⟩)=
      d.compactSmoothedJet n (σ m) (⟨t,ht⟩,⟨0,⟨le_rfl,d.hL.le⟩⟩) := by
    let K := scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
      (scalarSmoothingRadius_pos d.hL (σ m))
    change (K.iterDerivative n).average (d.weakLaw t) d.L=
      (K.iterDerivative n).average (d.weakLaw t) 0
    simpa only [zero_add] using (K.iterDerivative n).average_periodic (d.weakLaw t) 0
  simp_rw [he] at h₁
  exact tendsto_nhds_unique h₁ h₀

/-- The zeroth uniform limit is nonnegative at every point, including both
time traces. Strict positivity does not follow from this argument. -/
theorem uniformScalarLimit_nonnegative (d : SmoothPeriodicScalarInput)
    (σ : ℕ → ℕ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet 0 (σ m) z) f atTop)
    (z : ScalarClosedCylinder d.T d.L) : 0≤f z := by
  apply ge_of_tendsto (hlim.tendsto_at z)
  refine Eventually.of_forall (fun m => ?_)
  change 0≤(scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
    (scalarSmoothingRadius_pos d.hL (σ m))).average (d.weakLaw z.1) z.2
  apply integral_nonneg
  intro y
  rw [ScalarPeriodicKernel.circleTest_rep]
  exact scalarCompactKernel_nonnegative _ _ _ _ _

/-- The candidate continuous density retains unit mass at EVERY time.
This follows from uniform convergence and exact mass of the regularizations. -/
theorem uniformScalarLimit_mass (d : SmoothPeriodicScalarInput)
    (σ : ℕ → ℕ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet 0 (σ m) z) f atTop)
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    (∫ x in Icc 0 d.L, d.extendScalarCylinder f (t,x))=1 := by
  let K := fun m => scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
    (scalarSmoothingRadius_pos d.hL (σ m))
  have hu := d.compactSmoothedJet_slice_uniform_limit 0 σ f hlim t ht
  have he : Tendsto (fun m => ∫ x in Icc 0 d.L, d.smoothedDensity (K m) t x) atTop
      (𝓝 (∫ x in Icc 0 d.L, d.extendScalarCylinder f (t,x))) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall (fun m =>
        (d.smoothedDensity_smooth_space (K m) t).continuous.aestronglyMeasurable)
    · refine ⟨d.densityJetPointBudget 0,Eventually.of_forall (fun m => ?_)⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      simpa only [Real.norm_eq_abs,K,ScalarPeriodicKernel.iterDerivative] using d.compact_smoothed_jet_point_bound 0
        _ (scalarSmoothingRadius_pos d.hL (σ m)) (scalarSmoothingRadius_small d.hL (σ m)) t x ht hx
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hu.tendsto_at hx
  have hm (m : ℕ) : (∫ x in Icc 0 d.L, d.smoothedDensity (K m) t x)=1 :=
    (K m).average_mass d.hL
      (scalarCompactKernel_shift_mass _ _ _ _ (scalarSmoothingRadius_small d.hL (σ m))) (d.weakLaw t)
  simp_rw [hm] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

end SmoothPeriodicScalarInput
end
end LSV
