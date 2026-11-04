import LSV.ScalarNormalizationBracketConvergence
import LSV.L1MartingaleLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The same normalized continuous martingale has the deterministic
quadratic compensator t. The square-martingale limit is proved through
L2 convergence of the integrals and L1 convergence of their compensators. -/
theorem scalarNormalizationIntegralLimit_square_martingale
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hM : Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hQ : Martingale (d.scalarPathSquareCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hM2 : ∀ t, MemLp (d.scalarPathCompensated hT.le t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (I : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hI : Martingale I (scalarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (hI2 : ∀ t, MemLp (I t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (herr : ∀ t, Tendsto (fun n => ∫ z,
      (d.scalarNormalizationIntegralProcess hT.le n t z-I t z)^2 ∂(P:Measure _)) atTop (𝓝 0)) :
    Martingale (fun t z => (I t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) := by
  have hX2 (n : ℕ) (t) : MemLp (d.scalarNormalizationIntegralProcess hT.le n t) 2
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)) :=
    elementaryMartingaleProcess_memLp_two _ _ hM2 _ _ (n+1)
      (fun k _ => ((d.scalarNormalizationStep_adapted _ k).mono
        ((scalarNaturalPathFiltration d.T).le _)).aestronglyMeasurable)
      _ (fun k _ => d.scalarNormalizationStep_bound _ k) t
  have hQ' : Martingale (fun t z => (d.scalarPathCompensated hT.le t z)^2-d.scalarPathBracket hT.le t z)
      (scalarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
    have he : d.scalarPathSquareCompensated hT.le=
        (fun t z => (d.scalarPathCompensated hT.le t z)^2-d.scalarPathBracket hT.le t z) := by
      funext t z
      rfl
    rw [← he]
    exact hQ
  have hQn (n : ℕ) : Martingale (fun t z =>
      (d.scalarNormalizationIntegralProcess hT.le n t z)^2-
        d.scalarNormalizationTimeCompensator hT.le n t z)
      (scalarNaturalPathFiltration d.T) (P:Measure _) :=
    elementaryMartingaleProcess_square_compensated _ _ _ _ hM hQ' hM2 _
      (d.scalarNormalizationGrid_monotone hT n) _ (d.scalarNormalizationStep_adapted _)
      ((Real.sqrt d.amin)⁻¹) (by positivity) (d.scalarNormalizationStep_bound _) (n+1)
  exact martingale_square_compensator_of_limit (P:Measure C(Icc (0:ℝ) d.T,ℝ))
    (scalarNaturalPathFiltration d.T) (d.scalarNormalizationIntegralProcess hT.le)
    (d.scalarNormalizationTimeCompensator hT.le) hX2
    (d.scalarNormalizationTimeCompensator_integrable hT P) hQn I hI hI2
    (fun t => t.1) herr (d.scalarNormalizationTimeCompensator_L1_tendsto hT L hL P)

/-- From (H1) and any initial probability law, construct on the same Euler
limit a continuous normalized martingale I with I_0=0 and I²-t a martingale.
No Lévy characterization or Brownian conclusion is assumed or asserted. -/
theorem scalarEuler_exists_normalized_unit_bracket
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      Tendsto (fun n => d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P) ∧
      P.map (fun z => z ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
      Martingale (d.scalarPathSquareCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
      ∃ I : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        Martingale I (scalarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
        (∀ᵐ z ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)), Continuous (fun t => I t z)) ∧
        (∀ t, MemLp (I t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ))) ∧
        (∀ t, Tendsto (fun n => ∫ z,
          (d.scalarNormalizationIntegralProcess hT.le n t z-I t z)^2 ∂(P:Measure _)) atTop (𝓝 0)) ∧
        I ⟨0,⟨le_rfl,hT.le⟩⟩=ᵐ[(P:Measure C(Icc (0:ℝ) d.T,ℝ))] (fun _ => 0) ∧
        Martingale (fun t z => (I t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) := by
  obtain ⟨P,σ,hσ,hp,h0,hM,hQ,hinc⟩ :=
    d.scalarEuler_exists_martingale_limit hT D DD K hK hD hDD hb hsec hc μ₀
  have hM2 := d.scalarPathCompensated_memLp_two hT.le P
    (d.scalarPathBracket_continuous hT.le D DD K hK hD hDD hb hsec hc)
    (d.scalarPathCompensated_continuous hT.le D DD K hK hD hDD hb hsec hc)
    (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))) (by positivity) hinc
  obtain ⟨L,hL⟩ := d.original_scalar_extended_lipschitz D DD K hK hD hDD hb hsec hc
  obtain ⟨I,hI,hIc,hI2,herr,hIz⟩ :=
    d.scalarNormalizationIntegralProcess_exists_martingale_limit hT L hL P hM hQ hM2
  exact ⟨P,σ,hσ,hp,h0,hM,hQ,I,hI,hIc,hI2,herr,hIz,
    d.scalarNormalizationIntegralLimit_square_martingale hT L hL P hM hQ hM2 I hI hI2 herr⟩

end OriginalLSVCoefficientValues
end
end LSV
