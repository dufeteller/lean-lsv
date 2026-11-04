import LSV.UniformGridPrefixEstimates
import LSV.UniformGridItoApproximation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem uniformStepProcess_clock_grid_energy_le (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (H : ℕ → Ω → ℝ) (hH : ∀ k,AEStronglyMeasurable (H k) μ)
    (C : ℝ) (hb : ∀ k ω,|H k ω|≤C) (j : ℕ) (hj : j≤n+1) :
    (∫ ω,(elementaryMartingaleProcess (fun t (_ : Ω) => t.1) (d.scalarNormalizationGrid hT.le n)
      H (n+1) (d.scalarNormalizationGrid hT.le n j) ω)^2 ∂μ)≤
      d.T*d.scalarEulerMesh n*∑ k∈Finset.range j,∫ ω,(H k ω)^2 ∂μ := by
  have hi (k) : MemLp (H k) 2 μ := (memLp_const C).mono' (hH k) (ae_of_all _ (hb k))
  have hp := elementaryMartingaleProcess_memLp_two μ (fun t (_ : Ω) => (t:Icc (0:ℝ) d.T).1)
    (fun t => memLp_const _) (d.scalarNormalizationGrid hT.le n) H (n+1) (fun k _ => hH k) C (fun k _ => hb k)
    (d.scalarNormalizationGrid hT.le n j)
  rw [← integral_finsetSum _ (fun k _ => (hi k).integrable_sq),← integral_const_mul]
  exact integral_mono hp.integrable_sq
    ((integrable_finsetSum _ (fun k _ => (hi k).integrable_sq)).const_mul _)
    (d.uniformStepProcess_clock_grid_square hT n H j hj)

/-- The same stochastic energy bound at arbitrary times, controlled by
all cell energies. Grid-prefix estimates remain sharper at grid times. -/
theorem uniformStepProcess_all_time_energy_le (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ) (hW2 : ∀ t,MemLp (W t) 2 μ)
    (n : ℕ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H k))
    (C : ℝ) (hC : 0≤C) (hb : ∀ k ω,|H k ω|≤C) (t : Icc (0:ℝ) d.T) :
    (∫ ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) H (n+1) t ω)^2 ∂μ)≤
      d.scalarEulerMesh n*∑ k∈Finset.range (n+1),∫ ω,(H k ω)^2 ∂μ := by
  have hm := elementaryMartingaleProcess_martingale μ ℱ W hW hW2 _
    (d.scalarNormalizationGrid_monotone hT n) H hH C hb (n+1)
  have h2 := elementaryMartingaleProcess_memLp_two μ W hW2 (d.scalarNormalizationGrid hT.le n) H (n+1)
    (fun k _ => ((hH k).mono (ℱ.le _)).aestronglyMeasurable) C (fun k _ => hb k)
  have ht : t≤d.scalarNormalizationGrid hT.le n (n+1) := by
    rw [d.scalarNormalizationGrid_end hT n]
    exact t.2.2
  have he := martingale_square_integral_mono μ ℱ _ hm h2 t _ ht
  rw [d.uniformStepProcess_grid_energy hT μ ℱ W hW hQ hW2 n H hH C hC hb (n+1) le_rfl] at he
  exact he

/-- Pathwise full-budget estimate for the clock integral at every time. -/
theorem uniformStepProcess_clock_square_le_full (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (H : ℕ → Ω → ℝ) (C : ℝ) (hC : 0≤C)
    (hb : ∀ k ω,|H k ω|≤C) (t : Icc (0:ℝ) d.T) (ω : Ω) :
    (elementaryMartingaleProcess (fun u (_ : Ω) => u.1) (d.scalarNormalizationGrid hT.le n)
      H (n+1) t ω)^2≤d.T*d.scalarEulerMesh n*∑ k∈Finset.range (n+1),(H k ω)^2 := by
  have hm : Measurable (fun s => d.uniformStepField n H s ω) :=
    (measurable_of_countable (fun k => H k ω)).comp ((measurable_id.div_const (d.scalarEulerMesh n)).nat_floor)
  have h2 (u : ℝ) : MemLp (fun s => d.uniformStepField n H s ω) 2 (volume.restrict (Ioc 0 u)) :=
    (memLp_const C).mono' hm.aestronglyMeasurable (ae_of_all _ (fun s => hb _ ω))
  rw [d.uniformStepProcess_clock_identity hT n H C hC hb ω t]
  have he := square_integral_le_mass_mul_square (volume.restrict (Ioc 0 t.1)) _ (h2 t.1)
  simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal t.2.1] at he
  have hi : (∫ s in Ioc 0 t.1,(d.uniformStepField n H s ω)^2)≤
      ∫ s in Ioc 0 d.T,(d.uniformStepField n H s ω)^2 :=
    setIntegral_mono_set (h2 d.T).integrable_sq (ae_of_all _ (fun _ => sq_nonneg _))
      (ae_of_all _ (fun s hs => ⟨hs.1,hs.2.trans t.2.2⟩))
  have hb' := he.trans (mul_le_mul t.2.2 hi (integral_nonneg (fun _ => sq_nonneg _)) hT.le)
  rw [← d.uniformStepField_energy_identity hT n H C hC hb ω] at hb'
  have hs : (∑ k∈Finset.range (n+1),(H k ω)^2*
      ((d.scalarNormalizationGrid hT.le n (k+1)).1-(d.scalarNormalizationGrid hT.le n k).1))=
      d.scalarEulerMesh n*∑ k∈Finset.range (n+1),(H k ω)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [d.scalarNormalizationGrid_cell hT n k (Finset.mem_range.mp hk)]
    ring
  rw [hs] at hb'
  simpa only [mul_assoc] using hb'

theorem uniformStepProcess_clock_all_time_energy_le (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (H : ℕ → Ω → ℝ) (hH : ∀ k,AEStronglyMeasurable (H k) μ)
    (C : ℝ) (hC : 0≤C) (hb : ∀ k ω,|H k ω|≤C) (t : Icc (0:ℝ) d.T) :
    (∫ ω,(elementaryMartingaleProcess (fun t (_ : Ω) => t.1) (d.scalarNormalizationGrid hT.le n)
      H (n+1) t ω)^2 ∂μ)≤
      d.T*d.scalarEulerMesh n*∑ k∈Finset.range (n+1),∫ ω,(H k ω)^2 ∂μ := by
  have hi (k) : MemLp (H k) 2 μ := (memLp_const C).mono' (hH k) (ae_of_all _ (hb k))
  have hp := elementaryMartingaleProcess_memLp_two μ (fun t (_ : Ω) => (t:Icc (0:ℝ) d.T).1)
    (fun t => memLp_const _) (d.scalarNormalizationGrid hT.le n) H (n+1) (fun k _ => hH k) C (fun k _ => hb k) t
  rw [← integral_finsetSum _ (fun k _ => (hi k).integrable_sq),← integral_const_mul]
  exact integral_mono hp.integrable_sq
    ((integrable_finsetSum _ (fun k _ => (hi k).integrable_sq)).const_mul _)
    (d.uniformStepProcess_clock_square_le_full hT n H C hC hb t)

end OriginalLSVCoefficientValues
end
end LSV
