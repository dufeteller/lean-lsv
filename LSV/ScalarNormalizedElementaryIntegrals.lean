import LSV.ScalarNormalizationIntegrand
import LSV.ElementaryIntegralCompensator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Concrete left-adapted normalization on a deterministic cell. Time is
averaged rather than sampled; zero-length cells receive coefficient zero. -/
def scalarNormalizationStep (d : OriginalLSVCoefficientValues)
    (τ : ℕ → Icc (0:ℝ) d.T) (k : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  if 0<(τ (k+1)).1-(τ k).1 then
    (Real.sqrt (d.scalarEulerVariance (τ k).1 ((τ (k+1)).1-(τ k).1) (z (τ k))))⁻¹
  else 0

theorem scalarNormalizationStep_adapted (d : OriginalLSVCoefficientValues)
    (τ : ℕ → Icc (0:ℝ) d.T) (k : ℕ) :
    StronglyMeasurable[scalarNaturalPathFiltration d.T (τ k)] (d.scalarNormalizationStep τ k) := by
  have hz : StronglyMeasurable[scalarNaturalPathFiltration d.T (τ k)]
      (fun z : C(Icc (0:ℝ) d.T,ℝ) => z (τ k)) := by
    apply scalarPathPast_stronglyMeasurable (τ k) _ (by fun_prop)
    intro z w hw
    exact hw (τ k) le_rfl
  unfold scalarNormalizationStep
  split_ifs
  · exact (((d.scalarEulerVariance_measurable _ _).comp hz.measurable).sqrt.inv).stronglyMeasurable
  · exact stronglyMeasurable_const

theorem scalarNormalizationStep_bound (d : OriginalLSVCoefficientValues)
    (τ : ℕ → Icc (0:ℝ) d.T) (k : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarNormalizationStep τ k z| ≤ (Real.sqrt d.amin)⁻¹ := by
  unfold scalarNormalizationStep
  split_ifs with hh
  · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr d.amin_pos)
      (Real.sqrt_le_sqrt (d.scalarEulerVariance_bounds _ _ hh (z (τ k))).1)
  · simp only [abs_zero]
    positivity

/-- Extract L2 integrability of the compensated coordinate from the already
proved fourth-increment estimate, with no assumption on Z_0. -/
theorem scalarPathCompensated_memLp_two (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hA : ∀ t, Continuous (d.scalarPathBracket hT t))
    (hM : ∀ t, Continuous (d.scalarPathCompensated hT t))
    (C : ℝ) (hC : 0≤C)
    (hinc : ∀ s t : Icc (0:ℝ) d.T,
      (∫⁻ z, ENNReal.ofReal ((z t-z s)^4) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
        ENNReal.ofReal (C*(t.1-s.1)^2))
    (t : Icc (0:ℝ) d.T) :
    MemLp (d.scalarPathCompensated hT t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
  have hx := hinc ⟨0,⟨le_rfl,hT⟩⟩ t
  simp only [sub_zero] at hx
  have hm := d.scalarPathCompensated_fourth_bound hT P t (hA t) (C*t.1^2) (by positivity) hx
  exact (fourth_error_lower_moments _ _ (hM t).measurable _ (by positivity) hm).1

/-- All elementary normalization integrals, on all deterministic grids, live
on the SAME actual Euler limit law. The stochastic integral of the limiting
Borel integrand is not asserted by this theorem. -/
theorem scalarEuler_exists_normalized_elementary_integrals
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      Tendsto (fun n => d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P) ∧
      P.map (fun z => z ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T)
        (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
      Martingale (d.scalarPathSquareCompensated hT.le) (scalarNaturalPathFiltration d.T)
        (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
      ∀ (τ : ℕ → Icc (0:ℝ) d.T), Monotone τ → ∀ N : ℕ,
        let I := elementaryMartingaleProcess (d.scalarPathCompensated hT.le) τ (d.scalarNormalizationStep τ) N
        let B := elementaryIntegralCompensator (d.scalarPathBracket hT.le) τ (d.scalarNormalizationStep τ) N
        Martingale I (scalarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
        Martingale (fun t z => (I t z)^2-B t z) (scalarNaturalPathFiltration d.T)
          (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
        (∀ z, Continuous (fun t => I t z)) ∧
        (∀ t, MemLp (I t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ))) ∧
        (∫ z, (I (τ N) z)^2 ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))=
          ∑ k∈Finset.range N, ∫ z, (d.scalarNormalizationStep τ k z)^2*
            (d.scalarPathBracket hT.le (τ (k+1)) z-d.scalarPathBracket hT.le (τ k) z)
              ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
  obtain ⟨P,σ,hσ,hp,h0,hM,hQ,hinc⟩ :=
    d.scalarEuler_exists_martingale_limit hT D DD K hK hD hDD hb hsec hc μ₀
  have hM2 := d.scalarPathCompensated_memLp_two hT.le P
    (d.scalarPathBracket_continuous hT.le D DD K hK hD hDD hb hsec hc)
    (d.scalarPathCompensated_continuous hT.le D DD K hK hD hDD hb hsec hc)
    (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))) (by positivity) hinc
  refine ⟨P,σ,hσ,hp,h0,hM,hQ,?_⟩
  intro τ hτ N
  dsimp only
  have hH := d.scalarNormalizationStep_adapted τ
  have hbound := d.scalarNormalizationStep_bound τ
  refine ⟨elementaryMartingaleProcess_martingale _ _ _ hM hM2 τ hτ _ hH _ hbound N,
    elementaryMartingaleProcess_square_compensated _ _ _ _ hM hQ hM2 τ hτ _ hH _ (by positivity) hbound N,
    elementaryMartingaleProcess_continuous _ (d.scalarPathCompensated_continuous_time hT.le) τ _ N,
    elementaryMartingaleProcess_memLp_two _ _ hM2 τ _ N
      (fun k _ => ((hH k).mono ((scalarNaturalPathFiltration d.T).le _)).aestronglyMeasurable)
      _ (fun k _ => hbound k),?_⟩
  simp_rw [elementaryMartingaleProcess_terminal _ τ hτ]
  exact elementaryMartingaleIntegral_isometry _ _ _ _ hM hQ hM2 τ hτ _ N
    (fun k _ => hH k) _ (by positivity) (fun k _ => hbound k)

end OriginalLSVCoefficientValues
end
end LSV
