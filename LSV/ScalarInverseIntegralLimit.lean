import LSV.ScalarInverseElementaryIntegral
import LSV.ElementaryProcessComposition
import LSV.ElementaryIntegralContraction

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- Integrability of the square follows from an integrable compensated
square and a bounded compensator. No moment of the initial coordinate is used. -/
theorem martingale_memLp_two_of_bounded_compensator {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) ℱ μ)
    (C : ℝ) (hb : ∀ t ω,|A t ω|≤C) (t : ι) : MemLp (M t) 2 μ := by
  have hma := ((hM.stronglyMeasurable t).mono (ℱ.le t)).aestronglyMeasurable (μ := μ)
  have hqa := ((hQ.stronglyMeasurable t).mono (ℱ.le t)).aestronglyMeasurable (μ := μ)
  have ha : AEStronglyMeasurable (A t) μ := by
    have hh := (hma.pow 2).sub hqa
    change AEStronglyMeasurable (fun ω => (M t ω)^2-((M t ω)^2-A t ω)) μ at hh
    simpa only [sub_sub_cancel] using hh
  have hAi : Integrable (A t) μ := (integrable_const C).mono' ha (ae_of_all _ (hb t))
  apply (memLp_two_iff_integrable_sq hma).mpr
  have hh := (hQ.integrable t).add hAi
  change Integrable (fun ω => ((M t ω)^2-A t ω)+A t ω) μ at hh
  simpa only [sub_add_cancel] using hh

namespace OriginalLSVCoefficientValues

/-- The actual elementary integrals of the inverse normalization against W. -/
def scalarInverseIntegralProcess (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ) (n : ℕ) :=
  elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n)
    (d.scalarDenormalizationStep (d.scalarNormalizationGrid hT n)) (n+1)

/-- The exact inverse identity holds at every time, including within cells. -/
theorem scalarNormalizationIntegralProcess_inverse
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) (n : ℕ)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarInverseIntegralProcess hT.le (d.scalarNormalizationIntegralProcess hT.le n) n t z=
      d.scalarPathCompensated hT.le t z := by
  have hrecip (k : ℕ) (hk : k<n+1) (z : C(Icc (0:ℝ) d.T,ℝ)) :
      d.scalarDenormalizationStep (d.scalarNormalizationGrid hT.le n) k z*
        d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le n) k z=1 := by
    apply d.scalarDenormalizationStep_reciprocal
    rw [d.scalarNormalizationGrid_cell hT n k hk]
    exact d.scalarEulerMesh_pos hT n
  have h0 : d.scalarNormalizationGrid hT.le n 0=⟨0,⟨le_rfl,hT.le⟩⟩ := by
    apply Subtype.ext
    rw [d.scalarNormalizationGrid_value hT n 0 (by omega)]
    simp
  have hh := elementaryMartingaleProcess_same_grid_inverse (d.scalarPathCompensated hT.le)
    (d.scalarNormalizationGrid hT.le n) (d.scalarNormalizationGrid_monotone hT n)
    (d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le n))
    (d.scalarDenormalizationStep (d.scalarNormalizationGrid hT.le n)) (n+1) hrecip t z
  rw [d.scalarNormalizationGrid_end hT n,h0,min_eq_left (show t≤⟨d.T,⟨hT.le,le_rfl⟩⟩ from t.2.2),
    min_eq_right (show (⟨0,⟨le_rfl,hT.le⟩⟩:Icc (0:ℝ) d.T)≤t from t.2.1),
    d.scalarPathCompensated_zero,sub_zero] at hh
  exact hh

/-- A direct L2 estimate for inversion: a bounded predictable transform of
the martingale W-I_n is controlled by its own mean-square terminal error.
It avoids any exchange of two approximation limits. -/
theorem scalarInverseIntegralProcess_error_bound
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hM : Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hM2 : ∀ t,MemLp (d.scalarPathCompensated hT.le t) 2 (P:Measure _))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hW : Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hW2 : ∀ t,MemLp (W t) 2 (P:Measure _))
    (hW0 : W ⟨0,⟨le_rfl,hT.le⟩⟩=ᵐ[(P:Measure _)] (fun _ => 0))
    (n : ℕ) (t : Icc (0:ℝ) d.T) :
    (∫ z,(d.scalarInverseIntegralProcess hT.le W n t z-d.scalarPathCompensated hT.le t z)^2 ∂(P:Measure _))≤
      d.amax*(∫ z,(d.scalarNormalizationIntegralProcess hT.le n t z-W t z)^2 ∂(P:Measure _)) := by
  let I := d.scalarNormalizationIntegralProcess hT.le n
  let R := fun t z => W t z-I t z
  let τ := d.scalarNormalizationGrid hT.le n
  have hI : Martingale I (scalarNaturalPathFiltration d.T) (P:Measure _) :=
    elementaryMartingaleProcess_martingale _ _ _ hM hM2 τ (d.scalarNormalizationGrid_monotone hT n)
      _ (d.scalarNormalizationStep_adapted τ) _ (d.scalarNormalizationStep_bound τ) (n+1)
  have hI2 (u) : MemLp (I u) 2 (P:Measure _) :=
    elementaryMartingaleProcess_memLp_two _ _ hM2 τ _ (n+1)
      (fun k _ => ((d.scalarNormalizationStep_adapted τ k).mono
        ((scalarNaturalPathFiltration d.T).le _)).aestronglyMeasurable)
      _ (fun k _ => d.scalarNormalizationStep_bound τ k) u
  have hR : Martingale R (scalarNaturalPathFiltration d.T) (P:Measure _) := hW.sub hI
  have hR2 (u) : MemLp (R u) 2 (P:Measure _) := (hW2 u).sub (hI2 u)
  have hh := elementaryMartingaleProcess_L2_bound (P:Measure _) (scalarNaturalPathFiltration d.T)
    R hR hR2 τ (d.scalarNormalizationGrid_monotone hT n)
    (d.scalarDenormalizationStep τ) (n+1) (fun k _ => d.scalarDenormalizationStep_adapted τ k)
    (Real.sqrt d.amax) (Real.sqrt_nonneg _) (fun k _ => d.scalarDenormalizationStep_bound τ k) t
  have h0 : τ 0=⟨0,⟨le_rfl,hT.le⟩⟩ := by
    apply Subtype.ext
    rw [d.scalarNormalizationGrid_value hT n 0 (by omega)]
    simp
  have hN : τ (n+1)=⟨d.T,⟨hT.le,le_rfl⟩⟩ := d.scalarNormalizationGrid_end hT n
  rw [h0,hN,min_eq_left (show t≤⟨d.T,⟨hT.le,le_rfl⟩⟩ from t.2.2),
    min_eq_right (show (⟨0,⟨le_rfl,hT.le⟩⟩:Icc (0:ℝ) d.T)≤t from t.2.1),
    Real.sq_sqrt (d.amin_pos.le.trans d.amin_le_amax)] at hh
  have he (z) : d.scalarInverseIntegralProcess hT.le W n t z-d.scalarPathCompensated hT.le t z=
      elementaryMartingaleProcess R τ (d.scalarDenormalizationStep τ) (n+1) t z := by
    rw [← d.scalarNormalizationIntegralProcess_inverse hT n t z]
    exact elementaryMartingaleProcess_sub_integrator I W τ _ (n+1) t z
  simp_rw [he]
  apply hh.trans_eq
  congr 1
  apply integral_congr_ae
  filter_upwards [hW0] with z hz
  dsimp [R,I]
  rw [hz,d.scalarNormalizationIntegralProcess_zero]
  ring

/-- The elementary inverse integrals against the ACTUAL Brownian limit
converge in mean square at every time to the original compensated coordinate. -/
theorem scalarInverseIntegralProcess_L2_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hM : Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hM2 : ∀ t,MemLp (d.scalarPathCompensated hT.le t) 2 (P:Measure _))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hW : Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hW2 : ∀ t,MemLp (W t) 2 (P:Measure _))
    (hW0 : W ⟨0,⟨le_rfl,hT.le⟩⟩=ᵐ[(P:Measure _)] (fun _ => 0))
    (herr : ∀ t,Tendsto (fun n => ∫ z,
      (d.scalarNormalizationIntegralProcess hT.le n t z-W t z)^2 ∂(P:Measure _)) atTop (𝓝 0))
    (t : Icc (0:ℝ) d.T) :
    Tendsto (fun n => ∫ z,(d.scalarInverseIntegralProcess hT.le W n t z-
      d.scalarPathCompensated hT.le t z)^2 ∂(P:Measure _)) atTop (𝓝 0) := by
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => d.scalarInverseIntegralProcess_error_bound hT P hM hM2 W hW hW2 hW0 n t)
    (by simpa only [mul_zero] using (herr t).const_mul d.amax)

end OriginalLSVCoefficientValues
end
end LSV
