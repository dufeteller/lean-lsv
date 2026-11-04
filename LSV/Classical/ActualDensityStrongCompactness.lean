import LSV.ActualDensityStrongCompactness
import LSV.Classical.FiniteRankStrongCompactness

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Actual L1 distances from the genuinely compact reconstructions are
controlled by the proved uniform spatial approximation of the densities. -/
theorem density_compact_reconstruction_error (ε : ℝ) (hε : 0 < ε) :
    ∃ a : (Fin 2 → ℤ) →₀ ℂ, ∀ n,
      dist (S.densityL1 n) (S.fourierReconstructionL1 a n) ≤ ε := by
  obtain ⟨a,ha⟩ := S.density_finite_rank_approximation ε hε
  refine ⟨a,?_⟩
  intro n
  obtain ⟨_,hb⟩ := ha n
  have he : dist (S.densityL1 n) (S.fourierReconstructionL1 a n)=
      (∫ w, |S.density n w-finiteRankDensity g.initial.Lx g.initial.Ly
        (a.support.product (Finset.univ : Finset Bool))
        (fourierFilterTests g.initial.Lx g.initial.Ly)
        (fourierFilterOutputs g.initial.Lx g.initial.Ly a) ((S.trajectory n).gridDensity w.1) w.2|
        ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    have hp : S.densityL1 n =ᵐ[(volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)] S.density n :=
      (S.density_integrable n).coeFn_toL1
    filter_upwards [hp,S.fourier_reconstruction_representative a n] with w hp hq
    simp only [Real.dist_eq,hp,hq]
  rw [he]
  exact hb

/-- Strong precompactness of the constructed joint densities themselves,
in the full space-time L1 norm, on the fixed auxiliary smooth torus. -/
theorem density_L1_totallyBounded (hg : g.SmoothFactorTimeProfile) :
    TotallyBounded (Set.range S.densityL1) := by
  apply totallyBounded_of_compact_approximations
  intro ε hε
  obtain ⟨a,ha⟩ := S.density_compact_reconstruction_error ε hε
  let K := closure (Set.range (S.fourierReconstructionL1 a))
  have hK : IsCompact K :=
    (S.fourier_reconstruction_totallyBounded hg a).closure.isCompact_of_isClosed isClosed_closure
  refine ⟨K,hK,?_⟩
  rintro x ⟨n,rfl⟩
  exact ⟨S.fourierReconstructionL1 a n,subset_closure (Set.mem_range_self n),ha n⟩

/-- A single genuine strong subsequence of the actual finite solutions.
The limiting L1 density has the same space-time mass norm T. -/
theorem density_strong_subsequence (hg : g.SmoothFactorTimeProfile) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      Tendsto (S.densityL1 ∘ f) atTop (𝓝 p) ∧ ‖p‖=g.T ∧
      Tendsto (fun n => ∫ w, |S.density (f n) w-p w|
        ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) atTop (𝓝 0) := by
  have hc := (S.density_L1_totallyBounded hg).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨p,_,f,hf,hlim⟩ := hc.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  have hnorm := hlim.norm
  have hnormeq : (fun n => ‖(S.densityL1 ∘ f) n‖)=(fun _ : ℕ => g.T) := by
    funext n
    exact S.densityL1_norm (f n)
  rw [hnormeq] at hnorm
  have hp : ‖p‖=g.T := tendsto_nhds_unique hnorm tendsto_const_nhds
  refine ⟨f,hf,p,hlim,hp,?_⟩
  have hdist : Tendsto (fun n => dist (S.densityL1 (f n)) p) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,dist_self] using hlim.dist (tendsto_const_nhds (x := p))
  have he (n : ℕ) : dist (S.densityL1 (f n)) p=
      (∫ w, |S.density (f n) w-p w|
        ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(S.density_integrable (f n)).coeFn_toL1] with w hw
    simpa only [Real.dist_eq,densityL1] using congrArg (fun a => |a-p w|) hw
  simpa only [he] using hdist
end ClassicalSelectedFiniteDensitySequence

/-- Existence of the finite family and of its strong subsequence are both
proved. This is NOT yet the nonlinear weak PDE or the stochastic SDE. -/
theorem ClassicalPeriodicScalarCurve.exists_actual_density_strong_subsequence
    (g : ClassicalPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ S : ClassicalSelectedFiniteDensitySequence g, ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      Tendsto (S.densityL1 ∘ f) atTop (𝓝 p) ∧ ‖p‖=g.T ∧
      Tendsto (fun n => ∫ w, |S.density (f n) w-p w|
        ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) atTop (𝓝 0) := by
  obtain ⟨S⟩ := g.selected_density_sequence_exists hg
  exact ⟨S,S.density_strong_subsequence hg⟩
end
end LSV
