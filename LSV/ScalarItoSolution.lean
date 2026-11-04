import LSV.ScalarSDEPathFields

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A continuous adapted scalar solution on an arbitrary probability space.
The integral identity is stated through the canonical compensated coordinate;
no moment of the initial position is included. -/
structure IsScalarItoSolution (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (X : Ω → C(Icc (0:ℝ) d.T,ℝ)) : Prop where
  measurable : Measurable X
  adapted : StronglyAdapted ℱ (fun t ω => X ω t)
  integral : d.IsUniformGridItoIntegral hT μ ℱ W
    (fun s ω => d.scalarDiffusionReal hT s (X ω))
    (fun t ω => d.scalarPathCompensated hT t (X ω))

theorem IsScalarItoSolution.variance_measurable
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {X : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hX : d.IsScalarItoSolution hT μ ℱ W X) :
    Measurable (fun p : ℝ × Ω => d.scalarVarianceAlongPath hT p.1 (X p.2)) :=
  (d.scalarVarianceAlongPath_measurable hT).comp (measurable_fst.prodMk (hX.measurable.comp measurable_snd))

theorem IsScalarItoSolution.position_measurable
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {X : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hX : d.IsScalarItoSolution hT μ ℱ W X) :
    Measurable (fun p : ℝ × Ω => X p.2 (scalarTimeClamp d.T hT p.1)) := by
  have he : Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) =>
      p.2 (scalarTimeClamp d.T hT p.1)) := by fun_prop
  exact he.comp (measurable_fst.prodMk (hX.measurable.comp measurable_snd))

/-- The bounded finite-variation part is square integrable even when X_0
has no first or second moment. -/
theorem IsScalarItoSolution.bracket_memLp
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {X : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hX : d.IsScalarItoSolution hT μ ℱ W X) (t : Icc (0:ℝ) d.T) :
    MemLp (fun ω => d.scalarPathBracket hT t (X ω)) 2 μ := by
  apply (memLp_const (d.T*d.amax)).mono'
    ((d.scalarPathBracket_measurable hT t).comp hX.measurable).aestronglyMeasurable
  exact ae_of_all _ (fun ω => d.scalarPathBracket_bound hT t (X ω))

/-- The constructed weak SDE actually inhabits the solution interface used
for uniqueness, rather than leaving the interface's premises unverified. -/
theorem scalarEuler_exists_ito_solution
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
        Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        (∀ t,MemLp (W t) 2 (P:Measure _)) ∧
        Martingale (fun t z => (W t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        d.IsScalarItoSolution hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W id := by
  obtain ⟨P,σ,hσ,hP,h0,W,J,hWB,hW,hW2,hWQ,hJ,hJM,hJc,heq⟩ :=
    d.scalarEuler_exists_weak_sde hT D DD K hK hD hDD hb hsec hc μ₀
  have he : J=d.scalarPathCompensated hT.le := by
    funext t z
    have h := heq z t
    rw [scalarPathCompensated,d.scalarPathBracket_eq_integral_original]
    linarith
  rw [he] at hJ
  refine ⟨P,h0,W,hWB,hW,hW2,hWQ,measurable_id,?_,hJ⟩
  intro t
  apply scalarPathPast_stronglyMeasurable t _ (by fun_prop)
  intro z w hw
  exact hw t le_rfl

end OriginalLSVCoefficientValues
end
end LSV
