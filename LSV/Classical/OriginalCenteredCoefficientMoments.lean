import LSV.Classical.CenteredWeightedTransfer
import LSV.Classical.OriginalCoefficientMomentBudgets
import LSV.Classical.OriginalGlobalDensityExtraction

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Primitive coefficients in the same physical coordinates as the
centred density. Indices 0,1,2,3 denote V,V inverse,eta inverse,b. -/
def centeredPrimitiveWeight (d : OriginalLSVCoefficientValues) (i : Fin 4)
    (n : ℕ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  d.classicalPrimitiveWeight i n (w.1,w.2+(driftTorusRadius n,driftTorusRadius n))

theorem centeredPrimitiveWeight_measurable (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (i : Fin 4) (n : ℕ) : Measurable (d.centeredPrimitiveWeight i n) :=
  (d.classicalPrimitiveWeight_measurable hT n lam hlam μ₀ i).comp
    (measurable_fst.prodMk (measurable_snd.add_const _))

/-- Recentering exactly recovers the original concrete approximating
coefficients, including their price dependence. -/
theorem centeredPrimitiveWeight_identification (d : OriginalLSVCoefficientValues)
    (n : ℕ) (w : ℝ×(ℝ×ℝ)) :
    d.centeredPrimitiveWeight 0 n w=originalVarianceApproximation d.T n d.ell w ∧
    d.centeredPrimitiveWeight 1 n w=(originalVarianceApproximation d.T n d.ell w)⁻¹ ∧
    d.centeredPrimitiveWeight 2 n w=(originalDiffusionApproximation d.T d.etaMax n d.eta (w.1,w.2.2))⁻¹ ∧
    d.centeredPrimitiveWeight 3 n w=originalDriftApproximation d.T n d.b (w.1,w.2.2) := by
  have hx : w.2.1+driftTorusRadius n-(2*driftTorusRadius n)/2=w.2.1 := by ring
  have hy : w.2.2+driftTorusRadius n-(2*driftTorusRadius n)/2=w.2.2 := by ring
  constructor
  · change originalVarianceApproximation d.T n d.ell
      (w.1,(w.2.1+driftTorusRadius n-(2*driftTorusRadius n)/2,
      w.2.2+driftTorusRadius n-(2*driftTorusRadius n)/2))=_
    rw [hx,hy]
  constructor
  · change (originalVarianceApproximation d.T n d.ell
      (w.1,(w.2.1+driftTorusRadius n-(2*driftTorusRadius n)/2,
      w.2.2+driftTorusRadius n-(2*driftTorusRadius n)/2)))⁻¹=_
    rw [hx,hy]
  constructor
  · change (originalDiffusionApproximation d.T d.etaMax n d.eta
      (w.1,w.2.2+driftTorusRadius n-(2*driftTorusRadius n)/2))⁻¹=_
    rw [hy]
  · change originalDriftApproximation d.T n d.b
      (w.1,w.2.2+driftTorusRadius n-(2*driftTorusRadius n)/2)=_
    rw [hy]

/-- Uniform moments are transferred to the actual common whole-space
density, in the coordinates required by unbounded-product convergence. -/
theorem periodicEntropyFamily_centered_coefficient_moments
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (i : Fin 4) (r : ℝ) (hr : 0≤r) :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,
      Integrable (fun w=>|d.centeredPrimitiveWeight i n w|^r*
        d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n w)
        ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
      (∫ w,|d.centeredPrimitiveWeight i n w|^r*
        d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n w
        ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))≤C := by
  obtain ⟨C,hC,hb⟩:=d.classical_actual_primitive_weight_moments hT lam hlam μ₀ hi₀ i r hr
  refine ⟨C,hC,?_⟩
  intro n
  let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
  let S:=F.systems n
  let L:=F.limit n
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let U : ℝ×(ℝ×ℝ)→ℝ:=fun w=>|d.centeredPrimitiveWeight i n w|^r
  have hc : (g.initial.Lx/2,g.initial.Ly/2)=(driftTorusRadius n,driftTorusRadius n) := by
    change ((2*driftTorusRadius n)/2,(2*driftTorusRadius n)/2)=_
    congr 1 <;> ring
  have he (w : ℝ×(ℝ×ℝ)) : U (w.1,w.2-(g.initial.Lx/2,g.initial.Ly/2))=
      |d.classicalPrimitiveWeight i n w|^r := by
    dsimp only [U,centeredPrimitiveWeight]
    rw [hc,sub_add_cancel]
  obtain ⟨hi,hbound⟩ := hb n S L
  have hif : Integrable (fun w=>L.density w*U (w.1,w.2-(g.initial.Lx/2,g.initial.Ly/2)))
      S.occupationBase := by simpa only [he] using hi
  obtain ⟨hci,hce⟩:=S.centered_weighted_integrability_and_integral L U hif
  change Integrable (fun w=>S.centeredDensity L w*U w)
    ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) at hci
  change (∫ w,S.centeredDensity L w*U w
    ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))=
    ∫ w,L.density w*U (w.1,w.2-(g.initial.Lx/2,g.initial.Ly/2)) ∂S.occupationBase at hce
  constructor
  · simpa only [U,mul_comm,periodicEntropyFamilyDensity,F,S,L] using hci
  · have hb' : (∫ w,S.centeredDensity L w*U w
        ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))≤C := by
      rw [hce]
      simpa only [he] using hbound
    simpa only [U,mul_comm,periodicEntropyFamilyDensity,F,S,L] using hb'

end OriginalLSVCoefficientValues
end
end LSV
