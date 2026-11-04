import LSV.Classical.ActualRawPriceWeightMoment
import LSV.Classical.OriginalCenteredCoefficientMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A quadratic perspective-weight budget, uniform before choosing n and
the periodic weak solution. Only the original Gaussian-factor assumption
is used; the fourth conditional moments follow from G0. -/
theorem classical_actual_uniform_price_weight_square (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ))) :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,
      let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g,∀ L : S.StrongDensityLimit,
      Integrable (fun w=>|S.rawPricePerspectiveMultiplier L w|^(2:ℝ)*L.density w) S.occupationBase ∧
      (∫ w,|S.rawPricePerspectiveMultiplier L w|^(2:ℝ)*L.density w ∂S.occupationBase)≤C := by
  obtain ⟨C,hC,hb⟩:=d.classical_actual_uniform_conditional_budgets hT lam hlam μ₀ hi₀ 4 2 2
    (by norm_num) (by norm_num [Real.holderConjugate_iff])
  refine ⟨C*d.T,mul_nonneg hC hT.le,?_⟩
  intro n
  dsimp only
  intro S L
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  let F:=fun w=>|S.rawPricePerspectiveMultiplier L w|^(2:ℝ)*L.density w
  have hp:=(S.actual_density_active_rect_L1 L).1
  have hp0:=(S.actual_density_active_rect_L1 L).2.1
  have hm:=S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have hf : ∀ᵐ t ∂activeTimeMeasure d.T,
      Integrable (fun z=>F (t,z)) (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
      (∫ z,F (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤C:=by
    filter_upwards [hb n S L,hp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
      Measure.ae_ae_of_ae_prod hm] with t hb hp hp0 hm
    have hh:=S.actual_raw_price_weight_square_slice hg L t hp hp0 hm
      hb.2.1 hb.2.2.2.2.2.1
    refine ⟨hh.1,hh.2.trans ?_⟩
    have hW:=(hb.2.2.2.1)
    have hH:=(hb.2.2.2.2.2.2.2.1)
    change (∫ z,(S.actualPriceWeight L (t,z))⁻¹^(4:ℝ)*L.density (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤C at hW
    change (∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(1+S.limitEntropyKField L (t,x))^(4:ℝ))≤C at hH
    linarith
  have hfm : AEStronglyMeasurable F (activeRectMeasure d.T g.initial.Lx g.initial.Ly):=
    ((S.rawPricePerspectiveMultiplier_measurable hg L).norm.pow_const 2).aestronglyMeasurable.mul hp.aestronglyMeasurable
  obtain ⟨hi,hh⟩:=integrable_nonnegative_prod_of_fibre_bound (activeTimeMeasure d.T)
    (rectangleMeasure g.initial.Lx g.initial.Ly) F (fun _=>C) hfm
    (hp0.mono (fun w hw=>mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hw)) (integrable_const C) hf
  have he : S.occupationBase=activeRectMeasure d.T g.initial.Lx g.initial.Ly:=by
    change (compactTimeMeasure d.T).prod _=(activeTimeMeasure d.T).prod _
    congr 1
    exact Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume:Measure ℝ))).symm
  rw [he]
  refine ⟨hi,?_⟩
  have hmass : (activeTimeMeasure d.T).real univ=d.T:=by
    simp [activeTimeMeasure,Measure.real,Real.volume_Ioc,hT.le]
  simpa only [F,activeRectMeasure,integral_const,hmass,smul_eq_mul,mul_comm] using hh

/-- Multiplier in the physical coordinates of the common density family. -/
def periodicEntropyFamilyPriceMultiplier (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  (F.systems n).rawPricePerspectiveMultiplier (F.limit n)
    (w.1,w.2+(driftTorusRadius n,driftTorusRadius n))

theorem periodicEntropyFamily_centered_price_weight_square
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ))) :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,
      Integrable (fun w=>|d.periodicEntropyFamilyPriceMultiplier hT lam hlam.le μ₀ n w|^(2:ℝ)*
        d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n w)
        ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
      (∫ w,|d.periodicEntropyFamilyPriceMultiplier hT lam hlam.le μ₀ n w|^(2:ℝ)*
        d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n w
        ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))≤C := by
  obtain ⟨C,hC,hb⟩:=d.classical_actual_uniform_price_weight_square hT lam hlam μ₀ hi₀
  refine ⟨C,hC,?_⟩
  intro n
  let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
  let S:=F.systems n
  let L:=F.limit n
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let U:=fun w=>|d.periodicEntropyFamilyPriceMultiplier hT lam hlam.le μ₀ n w|^(2:ℝ)
  have hc : (g.initial.Lx/2,g.initial.Ly/2)=(driftTorusRadius n,driftTorusRadius n):=by
    change ((2*driftTorusRadius n)/2,(2*driftTorusRadius n)/2)=_
    congr 1 <;> ring
  have he (w:ℝ×(ℝ×ℝ)) : U (w.1,w.2-(g.initial.Lx/2,g.initial.Ly/2))=
      |S.rawPricePerspectiveMultiplier L w|^(2:ℝ):=by
    dsimp only [U,periodicEntropyFamilyPriceMultiplier]
    rw [hc,sub_add_cancel]
  obtain ⟨hi,hbound⟩:=hb n S L
  have hif : Integrable (fun w=>L.density w*U (w.1,w.2-(g.initial.Lx/2,g.initial.Ly/2)))
      S.occupationBase:=by simpa only [he,mul_comm] using hi
  obtain ⟨hci,hce⟩:=S.centered_weighted_integrability_and_integral L U hif
  change Integrable (fun w=>S.centeredDensity L w*U w)
    ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) at hci
  change (∫ w,S.centeredDensity L w*U w
    ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))=
    ∫ w,L.density w*U (w.1,w.2-(g.initial.Lx/2,g.initial.Ly/2)) ∂S.occupationBase at hce
  constructor
  · simpa only [U,mul_comm,periodicEntropyFamilyDensity,F,S,L] using hci
  · have hh : (∫ w,S.centeredDensity L w*U w
        ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))≤C:=by
      rw [hce]
      simpa only [he,mul_comm] using hbound
    simpa only [U,mul_comm,periodicEntropyFamilyDensity,F,S,L] using hh

end OriginalLSVCoefficientValues
end
end LSV
