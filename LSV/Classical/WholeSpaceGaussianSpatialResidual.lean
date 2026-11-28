import LSV.Classical.WholeSpaceGaussianIntegratedTaylor
import LSV.Classical.WholeSpaceGaussianCellAdjoint
import LSV.Classical.WholeSpaceGaussianNearReduction
import LSV.PlanarEulerAdjointResidualSum

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The actual residual on every cell is controlled by the integrated
Taylor remainder and the exact second-moment drift correction. -/
theorem localizedGaussianEuler_spatial_residual_uniform_bound
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃A B : ℝ, 0≤A ∧ 0≤B ∧ ∀j k : ℕ,k≤j →
      C.localizedGaussianEulerSpatialResidual H ε n j k ≤
        A*(Real.sqrt (planarEulerMesh d.T j))^3+B*(planarEulerMesh d.T j)^2 := by
  obtain ⟨Q,hQ,hR⟩ := C.normalizedEulerGaussianSource_uniform_remainder_L1 H hlampos hi₀ ε hε n
  obtain ⟨B,hB,hA⟩ := C.localizedGaussianEuler_drift_square_adjoint_uniform_L1 H hlampos hi₀ ε hε n
  refine ⟨Q/2,B,by positivity,hB,?_⟩
  intro j k hk
  let h := planarEulerMesh d.T j
  let t := (k:ℝ)*h
  let S := Metric.ball (0 : ℝ × ℝ) (2*((n:ℝ)+1))
  let F := C.localizedGaussianField H ε (4*n+3)
  let p := C.timeGaussianCutoffDensity ε n t
  let A := spatialAdjointDensity (fun _ _ => 0)
    (planarDriftSquareCovariance (F.eulerAveragedDrift t h)) p
  let R := fun x => ∫z, planarAdjointSourceRemainder
    (C.normalizedEulerGaussianSource H ε n t h) (Real.sqrt h) x z
  have hh : 0<h := planarEulerMesh_pos d.T hT j
  have he : ((k:ℝ)+1)*h=t+h := by dsimp [t]; ring
  have htu : t≤((k:ℝ)+1)*h := by rw [he]; linarith
  have ht : t∈Icc 0 d.T := eulerCell_subset_time d.T hT j k hk ⟨le_rfl,htu⟩
  have hu : t+h≤d.T := by
    rw [←he]
    exact (eulerCell_subset_time d.T hT j k hk ⟨htu,le_rfl⟩).2
  have hhT : h≤d.T := by linarith [ht.1]
  have hi := hR t ht h hh hhT (Real.sqrt h)
  have hAi := hA t ht h hh
  have hEq : ∀ᵐx ∂volume,
      C.localizedGaussianEulerNearDensity H ε n j k x-p x-
        (∫s in Ioc t (t+h), C.timeGaussianCutoffSource ε n t (s,x)) = h^2*A x+R x := by
    filter_upwards [C.normalizedEulerGaussianSource_integrated_taylor H hlampos hi₀ ε hε n t h ht hh hhT]
      with x hx
    rw [C.localizedGaussianEulerNearDensity_eq_profile_source H ε hε n j k x]
    change (∫z, C.normalizedEulerGaussianSource H ε n t h (x-Real.sqrt h • z) z) - p x - _ = _
    rw [hx,C.normalizedEulerGaussianMomentTaylor_eq_adjoint H hlampos hi₀ ε hε n t h ht.1 hh x,
      C.localizedGaussianEuler_cell_adjoint_eq H hlampos hi₀ ε hε n t h ht hh hu x]
    dsimp only [p,A,R,F]
    ring
  have hRle : (∫x in S, |R x|)≤(Real.sqrt h)^3*Q/2 := by
    refine (setIntegral_le_integral hi.2.2.1.abs (ae_of_all _ (fun x=>abs_nonneg (R x)))).trans ?_
    simpa only [abs_of_nonneg (Real.sqrt_nonneg h)] using hi.2.2.2.2
  change (∫x in S, |C.localizedGaussianEulerNearDensity H ε n j k x-p x-
      ∫s in Ioc t (((k:ℝ)+1)*h), C.timeGaussianCutoffSource ε n t (s,x)|) ≤ _
  rw [he]
  calc
    _ = ∫x in S, |h^2*A x+R x| :=
      integral_congr_ae ((hEq.filter_mono ae_restrict_le).mono (fun x hx => congrArg abs hx))
    _ ≤ ∫x in S, (h^2*|A x|+|R x|) := by
      apply integral_mono ((hAi.1.const_mul (h^2)).add hi.2.2.1).abs.integrableOn
        ((hAi.1.abs.const_mul (h^2)).add hi.2.2.1.abs).integrableOn
      intro x
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (sq_nonneg h)]; rfl)
    _ = h^2*(∫x in S, |A x|)+(∫x in S, |R x|) := by
      rw [integral_add (hAi.1.abs.const_mul (h^2)).integrableOn hi.2.2.1.abs.integrableOn,
        integral_const_mul]
    _ ≤ h^2*B+(Real.sqrt h)^3*Q/2 :=
      add_le_add (mul_le_mul_of_nonneg_left hAi.2 (sq_nonneg h)) hRle
    _ = _ := by ring

theorem localizedGaussianEuler_spatial_residual_sum_tendsto
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    Tendsto (C.localizedGaussianEulerSpatialResidualSum H ε n) atTop (𝓝 0) := by
  obtain ⟨A,B,_,_,hb⟩ := C.localizedGaussianEuler_spatial_residual_uniform_bound H hlampos hi₀ ε hε n
  exact planarEuler_sum_local_residual_tendsto d.T hT _ A B
    (fun j k _ => C.localizedGaussianEulerSpatialResidual_nonnegative H ε n j k) hb

theorem localizedGaussianEuler_near_error_tendsto
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    Tendsto (C.localizedGaussianEulerNearErrorSum H ε n) atTop (𝓝 0) :=
  C.localizedGaussianEuler_near_error_tendsto_of_spatial_residual H hlampos hi₀ ε hε n
    (C.localizedGaussianEuler_spatial_residual_sum_tendsto H hlampos hi₀ ε hε n)

theorem localizedGaussianEuler_killed_comparison
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ)
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hP : Tendsto (fun j=>C.localizedGaussianEulerContinuousLaw H ε (4*n+3) (σ j))
      atTop (𝓝 P)) :
    ∀t : Icc (0:ℝ) d.T,
      planarKilledLaw d.T P (2*((n:ℝ)+1)) t≤(C.timeGaussianLaw ε t : Measure (ℝ×ℝ)) :=
  C.localizedGaussianEuler_killed_comparison_of_near_error H hlampos hi₀ ε hε n σ hσ P hP
    (C.localizedGaussianEuler_near_error_tendsto H hlampos hi₀ ε hε n)

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
