import LSV.GaussianCharacteristicIndependence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A standard real Brownian motion relative to a specified filtration on
the finite interval [0,T]. Independence is from the whole past sigma-algebra.
The definition makes no assertion about a continuation beyond T. -/
structure FiniteHorizonBrownian {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ) (hT : 0≤T) (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) T → Ω → ℝ) : Prop where
  stronglyAdapted : StronglyAdapted ℱ W
  continuous_ae : ∀ᵐ ω ∂μ,Continuous (fun t => W t ω)
  zero_ae : W ⟨0,⟨le_rfl,hT⟩⟩=ᵐ[μ] (fun _ => 0)
  increment_law : ∀ s t : Icc (0:ℝ) T, ∀ hst : s≤t,
    HasLaw (fun ω => W t ω-W s ω) (gaussianReal 0 ⟨t.1-s.1,sub_nonneg.mpr hst⟩) μ
  increment_indep : ∀ s t : Icc (0:ℝ) T, s≤t →
    Indep (ℱ s) (MeasurableSpace.comap (fun ω => W t ω-W s ω)
      (inferInstance : MeasurableSpace ℝ)) μ

/-- Each one-time marginal has the usual centered normal law with variance t. -/
theorem FiniteHorizonBrownian.hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} {hT : 0≤T} {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) T → Ω → ℝ} (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (t : Icc (0:ℝ) T) : HasLaw (W t) (gaussianReal 0 ⟨t.1,t.2.1⟩) μ := by
  have hi := hW.increment_law ⟨0,⟨le_rfl,hT⟩⟩ t t.2.1
  simp only [sub_zero] at hi
  apply hi.congr
  filter_upwards [hW.zero_ae] with ω hω
  simp [hω]

/-- A finite-horizon version of Lévy's characterization with an explicit
fourth-moment budget. The proof derives the Gaussian increments and their
independence from characteristic functions, rather than importing them. -/
theorem finiteHorizonBrownian_of_unit_bracket_fourth {Ω : Type*}
    [MeasurableSpace Ω] (T : ℝ) (hT : 0≤T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0:ℝ) T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ,Continuous (fun t => M t ω))
    (hzero : M ⟨0,⟨le_rfl,hT⟩⟩=ᵐ[μ] (fun _ => 0))
    (hQ : Martingale (fun t ω => (M t ω)^2-t.1) ℱ μ)
    (hM2 : ∀ t,MemLp (M t) 2 μ)
    (K : ℝ) (hK : 0≤K)
    (hfour : ∀ s t : Icc (0:ℝ) T, s≤t →
      Integrable (fun ω => (M t ω-M s ω)^4) μ ∧
      (∫ ω,(M t ω-M s ω)^4 ∂μ)≤K*(t.1-s.1)^2) :
    FiniteHorizonBrownian T hT μ ℱ M := by
  have hi (s t : Icc (0:ℝ) T) (hst : s≤t) :=
    gaussian_independent_of_tested_characteristic (ℱ s) μ (ℱ.le s)
      (fun ω => M t ω-M s ω)
      (((hM.stronglyMeasurable t).mono (ℱ.le t)).measurable.sub
        ((hM.stronglyMeasurable s).mono (ℱ.le s)).measurable)
      ⟨t.1-s.1,sub_nonneg.mpr hst⟩
      (martingale_unit_bracket_gaussian_characteristic T μ ℱ M hM hQ hM2 K hK hfour s t hst)
  exact ⟨hM.stronglyAdapted,hcont,hzero,fun s t hst => (hi s t hst).1,
    fun s t hst => (hi s t hst).2⟩

end
end LSV
