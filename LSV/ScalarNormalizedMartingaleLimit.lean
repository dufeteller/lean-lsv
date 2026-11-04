import LSV.ScalarNormalizationIntegralLimit
import LSV.L2MartingaleLimit
import LSV.ContinuousMartingaleCompletion
import LSV.ScalarEulerGridTimes

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

def scalarNormalizationIntegralProcess (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ :=
  elementaryMartingaleProcess (d.scalarPathCompensated hT) (d.scalarNormalizationGrid hT n)
    (d.scalarNormalizationStep (d.scalarNormalizationGrid hT n)) (n+1)

theorem scalarNormalizationIntegralProcess_zero (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarNormalizationIntegralProcess hT n ⟨0,⟨le_rfl,hT⟩⟩ z=0 := by
  unfold scalarNormalizationIntegralProcess elementaryMartingaleProcess
  apply Finset.sum_eq_zero
  intro k hk
  have h0 (j : ℕ) : (⟨0,⟨le_rfl,hT⟩⟩ : Icc (0:ℝ) d.T)≤d.scalarNormalizationGrid hT n j :=
    (d.scalarNormalizationGrid hT n j).2.1
  simp only [elementaryMartingaleSegment,min_eq_left (h0 (k+1)),min_eq_left (h0 k),sub_self,mul_zero]

theorem scalarNormalizationIntegralLimit_zero (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (I : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hI2 : MemLp (I ⟨0,⟨le_rfl,hT⟩⟩) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (herr : Tendsto (fun n => ∫ z,
      (d.scalarNormalizationIntegralProcess hT n ⟨0,⟨le_rfl,hT⟩⟩ z-I ⟨0,⟨le_rfl,hT⟩⟩ z)^2
        ∂(P:Measure _)) atTop (𝓝 0)) :
    I ⟨0,⟨le_rfl,hT⟩⟩=ᵐ[(P:Measure C(Icc (0:ℝ) d.T,ℝ))] (fun _ => 0) := by
  simp only [d.scalarNormalizationIntegralProcess_zero,zero_sub,neg_sq] at herr
  have hz : (∫ z, (I ⟨0,⟨le_rfl,hT⟩⟩ z)^2 ∂(P:Measure _))=0 :=
    tendsto_nhds_unique tendsto_const_nhds herr
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun z => sq_nonneg _))
    hI2.integrable_sq).mp hz
  filter_upwards [hae] with z hz
  exact sq_eq_zero_iff.mp hz

theorem scalarNormalizationGrid_end (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) : d.scalarNormalizationGrid hT.le n (n+1)=⟨d.T,⟨hT.le,le_rfl⟩⟩ := by
  apply Subtype.ext
  rw [d.scalarNormalizationGrid_value hT n (n+1) le_rfl,d.scalarEulerMesh_covers]

theorem scalarNormalizationIntegralProcess_terminal (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (n : ℕ) :
    d.scalarNormalizationIntegralProcess hT.le n ⟨d.T,⟨hT.le,le_rfl⟩⟩ =
      d.scalarNormalizationTerminalIntegral hT.le n := by
  funext z
  change elementaryMartingaleProcess _ _ _ _ _ z = _
  rw [← d.scalarNormalizationGrid_end hT n,
    elementaryMartingaleProcess_terminal _ _ (d.scalarNormalizationGrid_monotone hT n)]
  rfl

theorem scalarNormalizationGrid_approximates (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (t : Icc (0:ℝ) d.T) :
    ∃ k : ℕ → ℕ, (∀ n, k n≤n+1) ∧
      Tendsto (fun n => d.scalarNormalizationGrid hT.le n (k n)) atTop (𝓝 t) := by
  refine ⟨fun n => d.scalarEulerRightIndex n t,fun n => (d.scalarEulerRightIndex_bounds hT n t).1,?_⟩
  have he (n : ℕ) : d.scalarNormalizationGrid hT.le n (d.scalarEulerRightIndex n t)=
      d.scalarEulerRightTime hT n t := by
    apply Subtype.ext
    rw [d.scalarNormalizationGrid_value hT n _ (d.scalarEulerRightIndex_bounds hT n t).1]
    rfl
  simpa only [he] using d.scalarEulerRightTime_tendsto hT t

/-- Actual normalization integrals converge in mean square at every time
to an adapted martingale with almost-surely continuous paths. -/
theorem scalarNormalizationIntegralProcess_exists_martingale_limit
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hM : Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hQ : Martingale (d.scalarPathSquareCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hM2 : ∀ t, MemLp (d.scalarPathCompensated hT.le t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ))) :
    ∃ I : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
      Martingale I (scalarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
      (∀ᵐ z ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)), Continuous (fun t => I t z)) ∧
      (∀ t, MemLp (I t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ))) ∧
      (∀ t, Tendsto (fun n => ∫ z,
        (d.scalarNormalizationIntegralProcess hT.le n t z-I t z)^2 ∂(P:Measure _)) atTop (𝓝 0)) ∧
      I ⟨0,⟨le_rfl,hT.le⟩⟩=ᵐ[(P:Measure C(Icc (0:ℝ) d.T,ℝ))] (fun _ => 0) := by
  have hI (n : ℕ) : Martingale (d.scalarNormalizationIntegralProcess hT.le n)
      (scalarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ)) :=
    elementaryMartingaleProcess_martingale _ _ _ hM hM2 _ (d.scalarNormalizationGrid_monotone hT n)
      _ (d.scalarNormalizationStep_adapted _) _ (d.scalarNormalizationStep_bound _) (n+1)
  have hI2 (n : ℕ) (t) : MemLp (d.scalarNormalizationIntegralProcess hT.le n t) 2
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)) :=
    elementaryMartingaleProcess_memLp_two _ _ hM2 _ _ (n+1)
      (fun k _ => ((d.scalarNormalizationStep_adapted _ k).mono
        ((scalarNaturalPathFiltration d.T).le _)).aestronglyMeasurable)
      _ (fun k _ => d.scalarNormalizationStep_bound _ k) t
  obtain ⟨Y,hY,_⟩ := d.scalarNormalizationTerminalIntegral_exists_L2_limit hT L hL P hM hQ hM2
  have hterm : Tendsto (fun n => (hI2 n ⟨d.T,⟨hT.le,le_rfl⟩⟩).toLp
      (d.scalarNormalizationIntegralProcess hT.le n ⟨d.T,⟨hT.le,le_rfl⟩⟩)) atTop (𝓝 Y) := by
    simpa only [d.scalarNormalizationIntegralProcess_terminal hT] using hY
  obtain ⟨I,hI,hc,hI2,herr⟩ := continuous_martingale_limit_of_terminal_L2_limit
    (P:Measure C(Icc (0:ℝ) d.T,ℝ)) (scalarNaturalPathFiltration d.T)
    (d.scalarNormalizationIntegralProcess hT.le) hI hI2
    (fun n => elementaryMartingaleProcess_continuous _
      (d.scalarPathCompensated_continuous_time hT.le) _ _ (n+1))
    ⟨d.T,⟨hT.le,le_rfl⟩⟩ (fun t => t.2.2)
    (d.scalarNormalizationGrid hT.le) (fun n => n+1)
    (d.scalarNormalizationGrid_monotone hT) (d.scalarNormalizationGrid_end hT)
    (d.scalarNormalizationGrid_approximates hT) Y hterm
  exact ⟨I,hI,hc,hI2,herr,d.scalarNormalizationIntegralLimit_zero hT.le P I (hI2 _) (herr _)⟩

/-- Construction from the original weak-derivative assumptions (H1), on
the same continuous-path Euler limit law. No new moment of the initial
law, time continuity, Brownian motion or energy convergence is assumed.
The normalized limiting martingale has almost-surely continuous paths. -/
theorem scalarEuler_exists_normalized_martingale_limit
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
        I ⟨0,⟨le_rfl,hT.le⟩⟩=ᵐ[(P:Measure C(Icc (0:ℝ) d.T,ℝ))] (fun _ => 0) := by
  obtain ⟨P,σ,hσ,hp,h0,hM,hQ,hinc⟩ :=
    d.scalarEuler_exists_martingale_limit hT D DD K hK hD hDD hb hsec hc μ₀
  have hM2 := d.scalarPathCompensated_memLp_two hT.le P
    (d.scalarPathBracket_continuous hT.le D DD K hK hD hDD hb hsec hc)
    (d.scalarPathCompensated_continuous hT.le D DD K hK hD hDD hb hsec hc)
    (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))) (by positivity) hinc
  obtain ⟨L,hL⟩ := d.original_scalar_extended_lipschitz D DD K hK hD hDD hb hsec hc
  exact ⟨P,σ,hσ,hp,h0,hM,hQ,
    d.scalarNormalizationIntegralProcess_exists_martingale_limit hT L hL P hM hQ hM2⟩

end OriginalLSVCoefficientValues
end
end LSV
