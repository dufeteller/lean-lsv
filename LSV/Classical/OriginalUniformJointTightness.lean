import LSV.Classical.OriginalUniformGaussian
import LSV.Classical.CenteredLawIdentification
import LSV.ScalarUniformTightness

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An explicit uniform tail radius from a Gaussian moment. No moment of
any other coordinate is required. -/
theorem gaussian_moment_uniform_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (κ B : ℝ) (hκ : 0<κ) (hB : 0≤B)
    (hi : Integrable (fun z=>Real.exp (κ*(f z)^2)) μ)
    (hb : (∫ z, Real.exp (κ*(f z)^2) ∂μ)≤B)
    (ε : ℝ) (hε : 0<ε) :
    let R:=1+B/(κ*ε)
    0<R ∧ μ {z | R< |f z|}≤ENNReal.ofReal ε := by
  let A:=B/(κ*ε)
  let R:=1+A
  have hA : 0≤A := div_nonneg hB (mul_pos hκ hε).le
  have hR : 0<R := by dsimp [R]; linarith
  have hden : 0<κ*R^2 := mul_pos hκ (sq_pos_of_pos hR)
  have hRA : A≤R^2 := by dsimp [R]; nlinarith [sq_nonneg A]
  have hBA : B=(κ*ε)*A := by dsimp [A]; field_simp
  have hbudget : B/(κ*R^2)≤ε := by
    apply (div_le_iff₀ hden).mpr
    calc B=(κ*ε)*A := hBA
      _≤(κ*ε)*R^2 := mul_le_mul_of_nonneg_left hRA (mul_pos hκ hε).le
      _=ε*(κ*R^2) := by ring
  refine ⟨hR,?_⟩
  have hm := (hi.div_const (κ*R^2)).measure_le_integral
    (ae_of_all _ (fun z=>div_nonneg (Real.exp_pos _).le hden.le))
    (s:={z | R< |f z|}) (fun z hz=>by
      apply (le_div_iff₀ hden).mpr
      have hs : R^2≤(f z)^2 := by
        have hh := (sq_le_sq₀ hR.le (abs_nonneg (f z))).mpr hz.le
        simpa only [sq_abs] using hh
      have he := Real.add_one_le_exp (κ*(f z)^2)
      nlinarith [mul_le_mul_of_nonneg_left hs hκ.le])
  rw [integral_div] at hm
  exact hm.trans (ENNReal.ofReal_le_ofReal
    ((div_le_div_of_nonneg_right hb hden.le).trans hbudget))

namespace OriginalLSVCoefficientValues

/-- The actual nonlinear laws have a common factor-tail radius at every
time, including zero, uniformly over all selected finite-system limits. -/
theorem classical_actual_uniform_factor_tail (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℝ, 0<R ∧ ∀ n : ℕ,
      let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
      let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ t∈Icc 0 d.T,
      (S.centeredLaw hg L t : Measure (ℝ×ℝ)) {z | R< |z.2|}≤ENNReal.ofReal ε := by
  obtain ⟨κ,B,hκ,hB,hbudget⟩ := d.classical_actual_uniform_gaussian hT lam hlam μ₀ hi₀
  refine ⟨1+B/(κ*ε),by positivity,?_⟩
  intro n
  dsimp only
  intro S L t ht
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  have hb:=(hbudget n S L).1 t ht
  have htail:=(gaussian_moment_uniform_tail
    (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))
    (fun z=>ClassicalSelectedFiniteDensitySequence.circleFactorRepresentative g (z 1)-g.initial.Ly/2)
    κ B hκ hB hb.1 hb.2 ε hε).2
  change Measure.map (centeredTorusRepresentative g.initial.Lx g.initial.Ly)
    (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) {z | _< |z.2|}≤_
  have hs : MeasurableSet {z : ℝ×ℝ | 1+B/(κ*ε)< |z.2|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd)
  rw [Measure.map_apply (centeredTorusRepresentative_measurable _ _) hs]
  exact htail

/-- Uniform spatial tightness of the SAME joint probability laws on
expanding centred tori. The price marginal is used through its existing
tightness theorem; no moment of the initial price is assumed. -/
theorem classical_actual_uniform_joint_tail (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℝ, 0<R ∧ ∀ n : ℕ,
      let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
      let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ t∈Icc 0 d.T,
      (S.centeredLaw hg L t : Measure (ℝ×ℝ)) (Icc (-R) R ×ˢ Icc (-R) R)ᶜ≤ENNReal.ofReal ε := by
  obtain ⟨Rx,hRx,hx⟩:=d.scalarCenteredLaw_uniform_tail hT lam hlam.le μ₀ (ε/2) (by positivity)
  obtain ⟨Ry,hRy,hy⟩:=d.classical_actual_uniform_factor_tail hT lam hlam μ₀ hi₀ (ε/2) (by positivity)
  let R:=max Rx Ry
  refine ⟨R,lt_of_lt_of_le hRx (le_max_left _ _),?_⟩
  intro n
  dsimp only
  intro S L t ht
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  let μ : Measure (ℝ×ℝ):=S.centeredLaw hg L t
  have hprice : μ {z | Rx< |z.1|}≤ENNReal.ofReal (ε/2) := by
    have he:=congrArg ProbabilityMeasure.toMeasure (d.original_centered_price_marginal hT n lam hlam.le μ₀ S L t ht)
    change Measure.map Prod.fst μ=_ at he
    have hh:=hx n t ht
    rw [←he,Measure.map_apply measurable_fst
      (measurableSet_lt measurable_const continuous_abs.measurable)] at hh
    exact hh
  have hfactor : μ {z | Ry< |z.2|}≤ENNReal.ofReal (ε/2) :=hy n S L t ht
  have hsub : (Icc (-R) R ×ˢ Icc (-R) R)ᶜ⊆
      {z : ℝ×ℝ | Rx< |z.1|} ∪ {z | Ry< |z.2|} := by
    intro z hz
    by_contra! hn
    have hn' : |z.1|≤Rx ∧ |z.2|≤Ry := by
      simpa only [mem_union,mem_setOf_eq,not_or,not_lt] using hn
    apply hz
    constructor
    · exact abs_le.mp (hn'.1.trans (le_max_left _ _))
    · exact abs_le.mp (hn'.2.trans (le_max_right _ _))
  calc μ (Icc (-R) R ×ˢ Icc (-R) R)ᶜ
    _≤μ ({z | Rx< |z.1|} ∪ {z | Ry< |z.2|}) := measure_mono hsub
    _≤μ {z | Rx< |z.1|}+μ {z | Ry< |z.2|} := measure_union_le _ _
    _≤ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) := add_le_add hprice hfactor
    _=ENNReal.ofReal ε := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- All actual limits, all torus indices and all times form a tight set.
This set includes every possible choice in the finite-system construction. -/
def classicalActualJointLawFamily (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ)) :
    Set (Measure (ℝ×ℝ)) :=
  {μ | ∃ n : ℕ,
    ∃ S : ClassicalSelectedFiniteDensitySequence (d.classicalScalarCurve hT n lam hlam μ₀),
    ∃ L : S.StrongDensityLimit, ∃ t∈Icc 0 d.T,
      μ=(S.centeredLaw (d.classicalScalarCurve_profile hT n lam hlam μ₀) L t : Measure (ℝ×ℝ))}

theorem classical_actual_joint_laws_isTight (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ))) :
    IsTightMeasureSet (d.classicalActualJointLawFamily hT lam hlam.le μ₀) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε=⊤
  · exact ⟨∅,isCompact_empty,fun _ _=>htop ▸ le_top⟩
  obtain ⟨R,hR,hbound⟩:=d.classical_actual_uniform_joint_tail hT lam hlam μ₀ hi₀
    ε.toReal (ENNReal.toReal_pos hε.ne' htop)
  refine ⟨Icc (-R) R ×ˢ Icc (-R) R,isCompact_Icc.prod isCompact_Icc,?_⟩
  rintro μ ⟨n,S,L,t,ht,rfl⟩
  exact (hbound n S L t ht).trans_eq (ENNReal.ofReal_toReal htop)

end OriginalLSVCoefficientValues
end
end LSV
