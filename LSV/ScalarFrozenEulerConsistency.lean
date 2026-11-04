import LSV.ScalarFrozenBracket
import LSV.UniformGridItoApproximation
import LSV.FiniteHorizonBrownianMartingales

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Euler coefficients frozen at the coordinate path, for consistency
before comparison with the recursively driven Euler scheme. -/
def scalarFrozenEulerProcess (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (n : ℕ) (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  z ⟨0,⟨le_rfl,hT⟩⟩-d.scalarFrozenBracket hT n t z/2+
    elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n)
      (d.scalarDenormalizationStep (d.scalarNormalizationGrid hT n)) (n+1) t z

/-- Cancellation of the initial value occurs before any L2 estimate.
Thus no second moment of the initial law is needed. -/
theorem scalarFrozenEulerProcess_error_identity (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (n : ℕ) (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarFrozenEulerProcess hT W n t z-z t=
      (d.scalarPathBracket hT t z-d.scalarFrozenBracket hT n t z)/2+
      (elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n)
        (d.scalarDenormalizationStep (d.scalarNormalizationGrid hT n)) (n+1) t z-
        d.scalarPathCompensated hT t z) := by
  simp only [scalarFrozenEulerProcess,scalarPathCompensated]
  ring

/-- Uniform-in-time L2 consistency on the actual weak solution. Both drift
and diffusion approximations are derived from the original Borel-in-time
coefficient; convergence of their stochastic integrals is not assumed. -/
theorem scalarFrozenEulerProcess_uniform_consistency
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W)
    (hJ : d.IsUniformGridItoIntegral hT.le (P:Measure _) (scalarNaturalPathFiltration d.T)
      W (d.scalarDiffusionReal hT.le) (d.scalarPathCompensated hT.le))
    (hJM : Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _)) :
    ∃ r : ℕ → ℝ,(∀ n,0≤r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n t,MemLp (fun z => d.scalarFrozenEulerProcess hT.le W n t z-z t) 2 (P:Measure _) ∧
        (∫ z,(d.scalarFrozenEulerProcess hT.le W n t z-z t)^2 ∂(P:Measure _))≤r n := by
  obtain ⟨r,hr,hrt,hre⟩ := hJ.uniform_approximation_error (hT:=hT) hJM hW.martingale
    hW.square_martingale hW.memLp_two
    (fun n => d.scalarDenormalizationStep (d.scalarNormalizationGrid hT.le n))
    (fun _ => Real.sqrt d.amax) (fun _ => Real.sqrt_nonneg _)
    (fun n k => d.scalarDenormalizationStep_adapted _ k)
    (fun n k => d.scalarDenormalizationStep_bound _ k)
    (d.scalarDenormalizationStepField_energy_tendsto hT L hL P)
  let e := fun n => ∫ z,(∫ s in Ioc 0 d.T,d.scalarFrozenVarianceError hT.le n s z) ∂(P:Measure _)
  refine ⟨fun n => d.T/2*e n+2*r n,?_,?_,?_⟩
  · intro n
    have he : 0≤e n := integral_nonneg (fun z => integral_nonneg (fun s => sq_nonneg _))
    exact add_nonneg (mul_nonneg (by positivity) he) (mul_nonneg (by norm_num) (hr n))
  · simpa only [mul_zero,add_zero] using
      ((d.scalarFrozenVarianceEnergy_tendsto hT L hL P).const_mul (d.T/2)).add (hrt.const_mul 2)
  · intro n t
    let A := d.scalarPathBracket hT.le t
    let B := d.scalarFrozenBracket hT.le n t
    let I := elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n)
      (d.scalarDenormalizationStep (d.scalarNormalizationGrid hT.le n)) (n+1) t
    let J := d.scalarPathCompensated hT.le t
    have hA : MemLp A 2 (P:Measure _) :=
      (memLp_const (d.T*d.amax)).mono' (d.scalarPathBracket_measurable hT.le t).aestronglyMeasurable
        (ae_of_all _ (d.scalarPathBracket_bound hT.le t))
    have hB := d.scalarFrozenBracket_memLp hT.le n t P
    have hI : MemLp I 2 (P:Measure _) := elementaryMartingaleProcess_memLp_two (P:Measure _) W hW.memLp_two
      _ _ (n+1) (fun k _ => ((d.scalarDenormalizationStep_adapted _ k).mono
        ((scalarNaturalPathFiltration d.T).le _)).aestronglyMeasurable)
      (Real.sqrt d.amax) (fun k _ => d.scalarDenormalizationStep_bound _ k) t
    have hJJ : MemLp J 2 (P:Measure _) := hJ.integral_memLp t
    have hd : MemLp (fun z => (A z-B z)/2+(I z-J z)) 2 (P:Measure _) := by
      have hh := ((hA.sub hB).mul_const (2:ℝ)⁻¹).add (hI.sub hJJ)
      change MemLp (fun z => (A z-B z)*2⁻¹+(I z-J z)) 2 (P:Measure _) at hh
      simpa only [div_eq_mul_inv] using hh
    have he : (fun z => d.scalarFrozenEulerProcess hT.le W n t z-z t)=
        (fun z => (A z-B z)/2+(I z-J z)) := funext (d.scalarFrozenEulerProcess_error_identity hT.le W n t)
    rw [he]
    refine ⟨hd,?_⟩
    have hb := d.scalarFrozenBracket_integral_error_bound hT.le P n t
    have hm := hre n t
    have hb' : (∫ z,(A z-B z)^2 ∂(P:Measure _))≤d.T*e n := by
      have hs (z) : (A z-B z)^2=(B z-A z)^2 := by ring
      simp_rw [hs]
      exact hb
    have htri : (∫ z,((A z-B z)/2+(I z-J z))^2 ∂(P:Measure _))≤
        (1/2:ℝ)*(∫ z,(A z-B z)^2 ∂(P:Measure _))+2*(∫ z,(I z-J z)^2 ∂(P:Measure _)) := by
      have hAB : Integrable (fun z => (A z-B z)^2) (P:Measure _) := (hA.sub hB).integrable_sq
      have hIJ : Integrable (fun z => (I z-J z)^2) (P:Measure _) := (hI.sub hJJ).integrable_sq
      rw [← integral_const_mul,← integral_const_mul,← integral_add (hAB.const_mul _) (hIJ.const_mul _)]
      apply integral_mono hd.integrable_sq ((hAB.const_mul _).add (hIJ.const_mul _))
      intro z
      change ((A z-B z)/2+(I z-J z))^2≤(1/2:ℝ)*(A z-B z)^2+2*(I z-J z)^2
      nlinarith [sq_nonneg ((A z-B z)/2-(I z-J z))]
    change (∫ z,(I z-J z)^2 ∂(P:Measure _))≤r n at hm
    simp_rw [d.scalarFrozenEulerProcess_error_identity]
    change (∫ z,((A z-B z)/2+(I z-J z))^2 ∂(P:Measure _))≤d.T/2*e n+2*r n
    nlinarith

/-- Consistency is obtained for an actual weak solution constructed from
H1, with an arbitrary initial law. No residual bound is an input. -/
theorem scalarEuler_exists_consistent_weak_solution
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),
      P.map (fun z => z ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      ∃ W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        d.IsUniformGridItoIntegral hT.le (P:Measure _) (scalarNaturalPathFiltration d.T)
          W (d.scalarDiffusionReal hT.le) (d.scalarPathCompensated hT.le) ∧
        ∃ r : ℕ → ℝ,(∀ n,0≤r n) ∧ Tendsto r atTop (𝓝 0) ∧
          ∀ n t,MemLp (fun z => d.scalarFrozenEulerProcess hT.le W n t z-z t) 2 (P:Measure _) ∧
            (∫ z,(d.scalarFrozenEulerProcess hT.le W n t z-z t)^2 ∂(P:Measure _))≤r n := by
  obtain ⟨P,σ,hσ,hP,h0,W,J,hWB,hW,hW2,hWQ,hJ,hJM,hJC,hSDE⟩ :=
    d.scalarEuler_exists_weak_sde hT D DD K hK hD hDD hb hsec hc μ₀
  have he : J=d.scalarPathCompensated hT.le := by
    funext t z
    have hs := hSDE z t
    rw [← d.scalarPathBracket_eq_integral_original hT.le t z] at hs
    dsimp only [scalarPathCompensated]
    linarith
  rw [he] at hJ hJM
  obtain ⟨L,hL⟩ := d.original_scalar_extended_lipschitz D DD K hK hD hDD hb hsec hc
  exact ⟨P,h0,W,hWB,hJ,d.scalarFrozenEulerProcess_uniform_consistency hT L hL P W hWB hJ hJM⟩

end OriginalLSVCoefficientValues
end
end LSV
