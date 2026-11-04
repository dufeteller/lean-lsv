import LSV.ScalarVarianceReplacement

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Construct the original diffusion and every concrete coefficient
approximation on one prescribed Brownian space, with possibly different
initial random variables. The same explicitly augmented filtration is used
for the whole family. Neither solutions nor initial moments are inputs. -/
theorem scalar_exists_common_strong_approximations
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) (μ₀n : ℕ → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → ℝ) (ξn : ℕ → Ω → ℝ)
    (hξ : Measurable[ℱ ⟨0,le_rfl,hT.le⟩] ξ)
    (hξn : ∀ n,Measurable[ℱ ⟨0,le_rfl,hT.le⟩] (ξn n))
    (hξlaw : HasLaw ξ (μ₀:Measure ℝ) ν)
    (hξnlaw : ∀ n,HasLaw (ξn n) (μ₀n n:Measure ℝ) ν)
    (V : Icc (0:ℝ) d.T → Ω → ℝ) (hV : FiniteHorizonBrownian d.T hT.le ν ℱ V) :
    ∃ (X : Ω → C(Icc (0:ℝ) d.T,ℝ))
      (Xn : ℕ → Ω → C(Icc (0:ℝ) d.T,ℝ)),
      FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν ℱ) V ∧
      d.IsScalarItoSolution hT.le ν (relativeCompletedFiltration ν ℱ) V X ∧
      (∀ n,(d.scalarApproximationData n).IsScalarItoSolution hT.le ν
        (relativeCompletedFiltration ν ℱ) V (Xn n)) ∧
      (∀ᵐ ω ∂ν,X ω ⟨0,le_rfl,hT.le⟩=ξ ω) ∧
      (∀ᵐ ω ∂ν,∀ n,Xn n ω ⟨0,le_rfl,hT.le⟩=ξn n ω) := by
  obtain ⟨F,-,C,-,-,hVB,hX,hX0⟩ := d.scalarSDE_exists_strong_solution hT
    D DD K hK hD hDD hb hsec hc μ₀ ν ℱ ξ hξ hξlaw V hV
  have hn (n : ℕ) : ∃ Y : Ω → C(Icc (0:ℝ) d.T,ℝ),
      (d.scalarApproximationData n).IsScalarItoSolution hT.le ν
        (relativeCompletedFiltration ν ℱ) V Y ∧
      (∀ᵐ ω ∂ν,Y ω ⟨0,le_rfl,hT.le⟩=ξn n ω) := by
    obtain ⟨Fn,-,Cn,-,-,-,hY,hY0⟩ := d.scalarApproximation_exists_strong_solution hT
      D DD K hK hD hDD hb hsec n (μ₀n n) ν ℱ (ξn n) (hξn n) (hξnlaw n) V hV
    exact ⟨fun ω => Fn (ξn n ω,Cn ω),hY,hY0⟩
  choose Xn hXn hXn0 using hn
  exact ⟨fun ω => F (ξ ω,C ω),Xn,hVB,hX,hXn,hX0,ae_all_iff.mpr hXn0⟩

end OriginalLSVCoefficientValues
end
end LSV
