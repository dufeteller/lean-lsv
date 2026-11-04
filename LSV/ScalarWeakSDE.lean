import LSV.ScalarNormalizedBrownian
import LSV.ScalarInverseIntegralLimit
import LSV.ScalarInverseIntegrand
import LSV.UniformGridItoIntegral

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem scalarDiffusionReal_eq_original (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarDiffusionReal hT t.1 z=d.scalarDiffusionIntegrand t z := by
  have ht : scalarTimeClamp d.T hT t.1=t := Subtype.ext (scalarTimeClamp_value d.T hT t.1 t.2)
  simp only [scalarDiffusionReal,extendedFactorDiffusion,ite_eq_left t.2,ht,scalarDiffusionIntegrand]

/-- Inversion in L2 identifies M as the Itô integral of sqrt(a), for the
same P and W. The energy convergence is derived from the original spatial
regularity; it is not assumed for the inverse approximants. -/
theorem scalarPathCompensated_isUniformGridItoIntegral
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hM : Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hM2 : ∀ t,MemLp (d.scalarPathCompensated hT.le t) 2 (P:Measure _))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hW : Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hW2 : ∀ t,MemLp (W t) 2 (P:Measure _))
    (hW0 : W ⟨0,⟨le_rfl,hT.le⟩⟩=ᵐ[(P:Measure _)] (fun _ => 0))
    (herr : ∀ t,Tendsto (fun n => ∫ z,
      (d.scalarNormalizationIntegralProcess hT.le n t z-W t z)^2 ∂(P:Measure _)) atTop (𝓝 0)) :
    d.IsUniformGridItoIntegral hT.le (P:Measure _) (scalarNaturalPathFiltration d.T)
      W (d.scalarDiffusionReal hT.le) (d.scalarPathCompensated hT.le) := by
  refine ⟨d.scalarDiffusionReal_measurable hT.le,
    ⟨Real.sqrt d.amax,d.scalarDiffusionReal_bound hT.le⟩,hM2,?_⟩
  refine ⟨fun n => d.scalarDenormalizationStep (d.scalarNormalizationGrid hT.le n),
    fun _ => Real.sqrt d.amax,fun _ => Real.sqrt_nonneg _,
    fun n k => d.scalarDenormalizationStep_adapted _ k,
    fun n k => d.scalarDenormalizationStep_bound _ k,?_,?_⟩
  · exact d.scalarDenormalizationStepField_energy_tendsto hT L hL P
  · exact d.scalarInverseIntegralProcess_L2_tendsto hT P hM hM2 W hW hW2 hW0 herr

/-- Weak existence for the ORIGINAL scalar SDE on [0,T], from (H1) and
an arbitrary initial probability. The integral is constructed by verified
L2 completion of predictable elementary integrals, with uniqueness proved
in IsUniformGridItoIntegral.unique_continuous. No strong existence, density
estimate, or identification with the analytic marginal is asserted here. -/
theorem scalarEuler_exists_weak_sde
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      Tendsto (fun n => d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P) ∧
      P.map (fun z => z ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      ∃ W J : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        (∀ t,MemLp (W t) 2 (P:Measure _)) ∧
        Martingale (fun t z => (W t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        d.IsUniformGridItoIntegral hT.le (P:Measure _) (scalarNaturalPathFiltration d.T)
          W (d.scalarDiffusionReal hT.le) J ∧
        Martingale J (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        (∀ z,Continuous (fun t => J t z)) ∧
        (∀ z t,z t=z ⟨0,⟨le_rfl,hT.le⟩⟩-
          (∫ s in Ioc 0 t.1,d.a (s,z (scalarTimeClamp d.T hT.le s)))/2+J t z) := by
  obtain ⟨P,σ,hσ,hP,h0,hM,hQ,W,hWB,hW,hW2,herr,hWQ⟩ :=
    d.scalarEuler_exists_normalized_brownian hT D DD K hK hD hDD hb hsec hc μ₀
  obtain ⟨L,hL⟩ := d.original_scalar_extended_lipschitz D DD K hK hD hDD hb hsec hc
  have hQ' : Martingale (fun t z => (d.scalarPathCompensated hT.le t z)^2-d.scalarPathBracket hT.le t z)
      (scalarNaturalPathFiltration d.T) (P:Measure _) := by
    have he : d.scalarPathSquareCompensated hT.le=
        (fun t z => (d.scalarPathCompensated hT.le t z)^2-d.scalarPathBracket hT.le t z) := by
      funext t z
      rfl
    rw [← he]
    exact hQ
  have hM2 (t) : MemLp (d.scalarPathCompensated hT.le t) 2 (P:Measure _) :=
    martingale_memLp_two_of_bounded_compensator (P:Measure _) (scalarNaturalPathFiltration d.T)
      (d.scalarPathCompensated hT.le) (d.scalarPathBracket hT.le) hM hQ'
      (d.T*d.amax) (d.scalarPathBracket_bound hT.le) t
  refine ⟨P,σ,hσ,hP,h0,W,d.scalarPathCompensated hT.le,hWB,hW,hW2,hWQ,
    d.scalarPathCompensated_isUniformGridItoIntegral hT L hL P hM hM2 W hW hW2 hWB.zero_ae herr,
    hM,d.scalarPathCompensated_continuous_time hT.le,?_⟩
  intro z t
  rw [scalarPathCompensated,d.scalarPathBracket_eq_integral_original]
  ring

end OriginalLSVCoefficientValues
end
end LSV
