import LSV.ActiveGeneratorTestConvergence

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

def generatorTestWeights (β : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : Fin 4 → ℝ × (ℝ × ℝ) → ℝ :=
  ![fun w => β w.1*((partialX (partialX φ) w.2-partialX φ w.2)/2),
    fun w => β w.1*partialY (partialX φ) w.2,
    fun w => β w.1*(partialY (partialY φ) w.2/2),
    fun w => β w.1*partialY φ w.2]

theorem generatorTestWeights_continuous (β : ℝ → ℝ) (hβ : Continuous β)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) : Continuous (generatorTestWeights β φ i) := by
  have hx := (smooth_partialX _ hφ).continuous
  have hxx := (smooth_partialX _ (smooth_partialX _ hφ)).continuous
  have hy := (smooth_partialY _ hφ).continuous
  have hyy := (smooth_partialY _ (smooth_partialY _ hφ)).continuous
  have hxy := (smooth_partialY _ (smooth_partialX _ hφ)).continuous
  fin_cases i
  · exact (hβ.comp continuous_fst).mul (((hxx.sub hx).div_const 2).comp continuous_snd)
  · exact (hβ.comp continuous_fst).mul (hxy.comp continuous_snd)
  · exact (hβ.comp continuous_fst).mul ((hyy.div_const 2).comp continuous_snd)
  · exact (hβ.comp continuous_fst).mul (hy.comp continuous_snd)

namespace SmoothPeriodicScalarCurve

def limitGeneratorFluxes (g : SmoothPeriodicScalarCurve) (p : ℝ × (ℝ × ℝ) → ℝ) : Fin 4 → (ℝ × ℝ) × ℝ → ℝ :=
  ![g.limitPriceFlux p,g.limitMixedFlux p,g.limitFactorDiffusionFlux p,g.limitFactorDriftFlux p]
def limitGeneratorKernel (g : SmoothPeriodicScalarCurve) (p : ℝ × (ℝ × ℝ) → ℝ)
    (β : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  ∑ i : Fin 4, generatorTestWeights β φ i (w.1.1,(w.1.2,w.2))*g.limitGeneratorFluxes p i w
end SmoothPeriodicScalarCurve
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}
def gridWeakGeneratorKernel (s : g.FiniteFourierTrajectory m κ) (φ : ℝ × ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).weakTestKernel φ z) t
end PeriodicScalarGrid.FiniteFourierTrajectory
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def associatedGeneratorFluxes (n : ℕ) : Fin 4 → (ℝ × ℝ) × ℝ → ℝ :=
  ![S.associatedPriceFlux n,S.associatedMixedFlux n,S.associatedFactorDiffusionFlux n,S.associatedFactorDriftFlux n]
def associatedGeneratorKernel (n : ℕ) (β : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  ∑ i : Fin 4, generatorTestWeights β φ i (w.1.1,(w.1.2,w.2))*S.associatedGeneratorFluxes n i w

/-- All four actual generator flux limits combine into the same weak
pairing, with the correct price-drift sign and mixed derivative. -/
theorem actual_generator_pairing_tendsto (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β : ℝ → ℝ) (hβ : Continuous β) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∀ n, Integrable (S.associatedGeneratorKernel (L.index n) β φ) (activeJointMeasure g.T g.initial.Lx g.initial.Ly)) ∧
    Integrable (g.limitGeneratorKernel L.density β φ) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Tendsto (fun n => ∫ w, S.associatedGeneratorKernel (L.index n) β φ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)
      atTop (𝓝 (∫ w, g.limitGeneratorKernel L.density β φ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)) := by
  have hOther := S.remaining_generator_flux_L1_limits hg L
  have hMix := S.associated_mixed_flux_L1_tendsto hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  have hi i (_hi : i ∈ (Finset.univ : Finset (Fin 4))) (n : ℕ) :
      Integrable (S.associatedGeneratorFluxes (L.index n) i) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
    have h := S.remaining_generator_flux_integrable hg (L.index n)
    fin_cases i
    · exact h.1
    · exact S.associated_mixed_flux_integrable hg (L.index n)
    · exact h.2.1
    · exact h.2.2
  have hlimi i (_hi : i ∈ (Finset.univ : Finset (Fin 4))) :
      Integrable (g.limitGeneratorFluxes L.density i) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
    fin_cases i
    · exact hOther.1.1
    · exact hMix.1
    · exact hOther.2.1.1
    · exact hOther.2.2.1
  have hc i (_hi : i ∈ (Finset.univ : Finset (Fin 4))) :
      Tendsto (fun n => ∫ w, |S.associatedGeneratorFluxes (L.index n) i w-g.limitGeneratorFluxes L.density i w|
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
    fin_cases i
    · exact hOther.1.2
    · exact hMix.2
    · exact hOther.2.1.2
    · exact hOther.2.2.2
  exact g.active_flux_sum_pairing_tendsto Finset.univ (generatorTestWeights β φ)
    (fun i _ => generatorTestWeights_continuous β hβ φ hφ i)
    (fun i n => S.associatedGeneratorFluxes (L.index n) i) (g.limitGeneratorFluxes L.density) hi hlimi hc

/-- The tested kernel is exactly the weak generator of the actual finite
coefficients and density on each active cell. -/
theorem associated_generator_kernel_equals_finite (n : ℕ) (β : ℝ → ℝ) (φ : ℝ × ℝ → ℝ)
    (w : (ℝ × ℝ) × ℝ) (ht : w.1.1 ∈ Ioc 0 g.T) :
    S.associatedGeneratorKernel n β φ w=β w.1.1*(S.trajectory n).gridWeakGeneratorKernel φ w.1.1 (w.1.2,w.2) := by
  let s := S.trajectory n
  have ht' : w.1.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rw [g.total_grid_time (n+1) (Nat.succ_pos n)]; exact ht
  obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) w.1.1 ht'
  have h := S.associated_generator_fluxes_equal_finite n w ht
  simp only [associatedGeneratorKernel,associatedGeneratorFluxes,generatorTestWeights,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero]
  rw [h.1,h.2.1,h.2.2,S.associated_mixed_flux_equals_finite n w ht]
  unfold PeriodicScalarGrid.FiniteFourierTrajectory.gridPriceFlux PeriodicScalarGrid.FiniteFourierTrajectory.gridFactorDiffusionFlux
    PeriodicScalarGrid.FiniteFourierTrajectory.gridFactorDriftFlux PeriodicScalarGrid.FiniteFourierTrajectory.gridMixedFlux
    PeriodicScalarGrid.FiniteFourierTrajectory.gridWeakGeneratorKernel
  simp_rw [finiteCellStep_on_cell _ (g.toScalarGrid (n+1) (Nat.succ_pos n)).positive_tau _ i w.1.1 hi]
  unfold TorusLSVData.weakTestKernel
  ring
/-- The full weak generator pairing of the true finite cells converges;
this is the right-hand side needed for the time-distributional equation. -/
theorem finite_generator_pairing_tendsto (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β : ℝ → ℝ) (hβ : Continuous β) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ,
      β w.1.1*(S.trajectory (L.index n)).gridWeakGeneratorKernel φ w.1.1 (w.1.2,w.2)
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop
      (𝓝 (∫ w, g.limitGeneratorKernel L.density β φ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)) := by
  have hh := (S.actual_generator_pairing_tendsto hg L β hβ φ hφ).2.2
  have he (n : ℕ) : (∫ w : (ℝ × ℝ) × ℝ,
      β w.1.1*(S.trajectory (L.index n)).gridWeakGeneratorKernel φ w.1.1 (w.1.2,w.2)
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)=
      (∫ w, S.associatedGeneratorKernel (L.index n) β φ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
    apply integral_congr_ae
    filter_upwards [active_joint_ae_cylinder g.T g.initial.Lx g.initial.Ly] with w hw
    rw [S.associated_generator_kernel_equals_finite (L.index n) β φ w hw.1]
  simpa only [he] using hh
end SelectedFiniteDensitySequence
end
end LSV
