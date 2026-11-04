import LSV.ScalarNormalizedBracketLimit
import LSV.ScalarCompensatedFourthIncrements
import LSV.ElementaryIntegralIncrement
import LSV.L2FourthMomentLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The actual normalized integral inherits a fourth-moment increment
bound. Its moment hypothesis is on the Euler-limit coordinate, already
proved by the construction, not on I or its approximating integrals. -/
theorem scalarNormalizationIntegralLimit_fourth_moments
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hA : ∀ t,Continuous (d.scalarPathBracket hT.le t))
    (hMc : ∀ t,Continuous (d.scalarPathCompensated hT.le t))
    (hM : Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hM2 : ∀ t,MemLp (d.scalarPathCompensated hT.le t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (C : ℝ) (hC : 0≤C)
    (hinc : ∀ s t : Icc (0:ℝ) d.T,
      (∫⁻ z,ENNReal.ofReal ((z t-z s)^4) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
        ENNReal.ofReal (C*(t.1-s.1)^2))
    (I : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hI2 : ∀ t,MemLp (I t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (herr : ∀ t,Tendsto (fun n => ∫ z,
      (d.scalarNormalizationIntegralProcess hT.le n t z-I t z)^2 ∂(P:Measure _)) atTop (𝓝 0)) :
    ∃ K : ℝ, 0≤K ∧ ∀ s t : Icc (0:ℝ) d.T, s≤t →
      Integrable (fun z => (I t z-I s z)^4) (P:Measure _) ∧
      (∫ z,(I t z-I s z)^4 ∂(P:Measure _))≤K*(t.1-s.1)^2 := by
  obtain ⟨K,hK,hKb⟩ := d.scalarPathCompensated_increment_fourth_moments hT.le P hA hMc C hC hinc
  let B := (Real.sqrt d.amin)⁻¹
  refine ⟨(4*B^2*Real.sqrt K)^2,sq_nonneg _,?_⟩
  intro s t hst
  have hX2 (n : ℕ) (t) : MemLp (d.scalarNormalizationIntegralProcess hT.le n t) 2
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)) :=
    elementaryMartingaleProcess_memLp_two _ _ hM2 _ _ (n+1)
      (fun k _ => ((d.scalarNormalizationStep_adapted _ k).mono
        ((scalarNaturalPathFiltration d.T).le _)).aestronglyMeasurable)
      _ (fun k _ => d.scalarNormalizationStep_bound _ k) t
  have hX4 (n : ℕ) :
      Integrable (fun z => (d.scalarNormalizationIntegralProcess hT.le n t z-
        d.scalarNormalizationIntegralProcess hT.le n s z)^4) (P:Measure _) ∧
      (∫ z,(d.scalarNormalizationIntegralProcess hT.le n t z-
        d.scalarNormalizationIntegralProcess hT.le n s z)^4 ∂(P:Measure _))≤
          (4*B^2*Real.sqrt K)^2*(t.1-s.1)^2 := by
    have hs : d.scalarNormalizationGrid hT.le n 0≤s := by
      change (d.scalarNormalizationGrid hT.le n 0).1≤s.1
      rw [d.scalarNormalizationGrid_value hT n 0 (by omega)]
      simpa only [Nat.cast_zero,zero_mul] using s.2.1
    have ht : t≤d.scalarNormalizationGrid hT.le n (n+1) := by
      rw [d.scalarNormalizationGrid_end hT n]
      exact t.2.2
    have hh := elementaryMartingaleProcess_increment_fourth_moment
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)) (scalarNaturalPathFiltration d.T)
      (d.scalarPathCompensated hT.le) hM hM2 (fun t => t.1) (fun _ _ h => h) K hK
      (fun s t hst => (hKb s t hst).1) (fun s t hst => (hKb s t hst).2)
      (d.scalarNormalizationGrid hT.le n) (d.scalarNormalizationGrid_monotone hT n)
      (d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le n))
      (d.scalarNormalizationStep_adapted _) B (by dsimp [B]; positivity)
      (d.scalarNormalizationStep_bound _) (n+1) s t hst hs ht
    simpa only [scalarNormalizationIntegralProcess,mul_pow] using hh
  apply fourth_budget_of_L2_limit (P:Measure C(Icc (0:ℝ) d.T,ℝ))
    (fun n z => d.scalarNormalizationIntegralProcess hT.le n t z-
      d.scalarNormalizationIntegralProcess hT.le n s z) (fun z => I t z-I s z)
    (fun n => (hX2 n t).sub (hX2 n s)) ((hI2 t).sub (hI2 s))
    (fun n => (hX4 n).1) _ (fun n => (hX4 n).2)
  exact L2_limit_sub _ _ _ _ _ (fun n => hX2 n t) (fun n => hX2 n s)
    (hI2 t) (hI2 s) (herr t) (herr s)

/-- From the original hypotheses alone, the same normalized martingale
has deterministic bracket and a derived fourth-moment increment bound. -/
theorem scalarEuler_exists_normalized_unit_bracket_fourth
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
        Martingale (fun t z => (I t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        ∃ K₄ : ℝ, 0≤K₄ ∧ ∀ s t : Icc (0:ℝ) d.T, s≤t →
          Integrable (fun z => (I t z-I s z)^4) (P:Measure _) ∧
          (∫ z,(I t z-I s z)^4 ∂(P:Measure _))≤K₄*(t.1-s.1)^2 := by
  obtain ⟨P,σ,hσ,hp,h0,hM,hQ,hinc⟩ :=
    d.scalarEuler_exists_martingale_limit hT D DD K hK hD hDD hb hsec hc μ₀
  have hM2 := d.scalarPathCompensated_memLp_two hT.le P
    (d.scalarPathBracket_continuous hT.le D DD K hK hD hDD hb hsec hc)
    (d.scalarPathCompensated_continuous hT.le D DD K hK hD hDD hb hsec hc)
    (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))) (by positivity) hinc
  obtain ⟨L,hL⟩ := d.original_scalar_extended_lipschitz D DD K hK hD hDD hb hsec hc
  obtain ⟨I,hI,hIc,hI2,herr,hIz⟩ :=
    d.scalarNormalizationIntegralProcess_exists_martingale_limit hT L hL P hM hQ hM2
  have hfour := d.scalarNormalizationIntegralLimit_fourth_moments hT P
    (d.scalarPathBracket_continuous hT.le D DD K hK hD hDD hb hsec hc)
    (d.scalarPathCompensated_continuous hT.le D DD K hK hD hDD hb hsec hc)
    hM hM2 (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))) (by positivity) hinc I hI2 herr
  exact ⟨P,σ,hσ,hp,h0,hM,hQ,I,hI,hIc,hI2,herr,hIz,
    d.scalarNormalizationIntegralLimit_square_martingale hT L hL P hM hQ hM2 I hI hI2 herr,hfour⟩

end OriginalLSVCoefficientValues
end
end LSV
