import LSV.SpatialGaussianKernelJets
import LSV.SpatialWeightedConvolutionL1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

def spatialGaussianJetOrders : Fin 6→Fin 3×Fin 3 := ![(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]

def spatialGaussianJet (A : ℝ) (i : Fin 6) : ℝ×ℝ→ℝ :=
  spatialGaussianTensor A (spatialGaussianJetOrders i).1 (spatialGaussianJetOrders i).2

theorem spatialGaussianTensor_partialX_shift (A : ℝ) (hA : 0<A) (i : Fin 2) (j : Fin 3) :
    partialX (spatialGaussianTensor A i.castSucc j)=spatialGaussianTensor A i.succ j := by
  funext z
  exact spatialGaussianTensor_partialX A hA i.castSucc j z

theorem spatialGaussianTensor_partialY_shift (A : ℝ) (hA : 0<A) (i : Fin 3) (j : Fin 2) :
    partialY (spatialGaussianTensor A i j.castSucc)=spatialGaussianTensor A i j.succ := by
  funext z
  exact spatialGaussianTensor_partialY A hA i j.castSucc z

theorem spatialGaussianKernel_eq_tensor (A : ℝ) (hA : 0<A) :
    spatialGaussianKernel A=spatialGaussianTensor A 0 0 := by
  funext z
  simp only [spatialGaussianKernel,gaussianHeatKernel_eq_pdf A _ hA.le]
  rfl

/-- Identification with the genuine six spatial jets, including the mixed
second derivative. -/
theorem spatialGaussianKernel_jet (A : ℝ) (hA : 0<A) (i : Fin 6) :
    spatialTestJet (spatialGaussianKernel A) i=spatialGaussianJet A i := by
  rw [spatialGaussianKernel_eq_tensor A hA]
  have hx : partialX (spatialGaussianTensor A 0 0)=spatialGaussianTensor A 1 0 :=
    spatialGaussianTensor_partialX_shift A hA 0 0
  have hy : partialY (spatialGaussianTensor A 0 0)=spatialGaussianTensor A 0 1 :=
    spatialGaussianTensor_partialY_shift A hA 0 0
  fin_cases i
  · rfl
  · exact spatialGaussianTensor_partialX_shift A hA 0 0
  · exact spatialGaussianTensor_partialY_shift A hA 0 0
  · change partialX (partialX (spatialGaussianTensor A 0 0))=spatialGaussianTensor A 2 0
    rw [hx]
    exact spatialGaussianTensor_partialX_shift A hA 1 0
  · change partialY (partialX (spatialGaussianTensor A 0 0))=spatialGaussianTensor A 1 1
    rw [hx]
    exact spatialGaussianTensor_partialY_shift A hA 1 0
  · change partialY (partialY (spatialGaussianTensor A 0 0))=spatialGaussianTensor A 0 2
    rw [hy]
    exact spatialGaussianTensor_partialY_shift A hA 0 1

theorem spatialGaussianJet_measurable (i : Fin 6) :
    Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialGaussianJet w.1 i w.2) :=
  spatialGaussianTensor_measurable _ _

theorem spatialGaussianJet_uniform_L1_bound (lo : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀A : ℝ,lo≤A→∀i : Fin 6,
      Integrable (spatialGaussianJet A i) volume ∧ (∫z,‖spatialGaussianJet A i z‖)≤B := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianTensor_uniform_L1_bound lo hlo
  exact ⟨B,hB,fun A hA i=>hb A hA _ _⟩

theorem spatialGaussianTensor_convolution_partialX
    (μ : Measure (ℝ×ℝ)) (A : ℝ) (hA : 0<A) (f : ℝ×ℝ→ℝ)
    (hfm : Measurable f) (hfi : Integrable f μ) (i : Fin 2) (j : Fin 3) :
    partialX (spatialWeightedConvolution μ (spatialGaussianTensor A i.castSucc j) f)=
      spatialWeightedConvolution μ (spatialGaussianTensor A i.succ j) f := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianTensor_uniform_C1_bound A A hA
  funext z
  change fderiv ℝ (spatialWeightedConvolution μ (spatialGaussianTensor A i.castSucc j) f) z (1,0)=_
  rw [spatialWeightedConvolution_fderiv_apply μ _ f
    ((spatialGaussianTensor_contDiff A i.castSucc j).of_le (by simp)) hfm hfi B B
    (fun y=>(hb A ⟨le_rfl,le_rfl⟩ i.castSucc j y).1)
    (fun y=>(hb A ⟨le_rfl,le_rfl⟩ i.castSucc j y).2)]
  change spatialWeightedConvolution μ (partialX (spatialGaussianTensor A i.castSucc j)) f z=_
  rw [spatialGaussianTensor_partialX_shift A hA]

theorem spatialGaussianTensor_convolution_partialY
    (μ : Measure (ℝ×ℝ)) (A : ℝ) (hA : 0<A) (f : ℝ×ℝ→ℝ)
    (hfm : Measurable f) (hfi : Integrable f μ) (i : Fin 3) (j : Fin 2) :
    partialY (spatialWeightedConvolution μ (spatialGaussianTensor A i j.castSucc) f)=
      spatialWeightedConvolution μ (spatialGaussianTensor A i j.succ) f := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianTensor_uniform_C1_bound A A hA
  funext z
  change fderiv ℝ (spatialWeightedConvolution μ (spatialGaussianTensor A i j.castSucc) f) z (0,1)=_
  rw [spatialWeightedConvolution_fderiv_apply μ _ f
    ((spatialGaussianTensor_contDiff A i j.castSucc).of_le (by simp)) hfm hfi B B
    (fun y=>(hb A ⟨le_rfl,le_rfl⟩ i j.castSucc y).1)
    (fun y=>(hb A ⟨le_rfl,le_rfl⟩ i j.castSucc y).2)]
  change spatialWeightedConvolution μ (partialY (spatialGaussianTensor A i j.castSucc)) f z=_
  rw [spatialGaussianTensor_partialY_shift A hA]

/-- Each actual spatial derivative of the smoothed coefficient-law flux
is the convolution with the corresponding differentiated Gaussian.
The original coefficient has only Borel measurability and L1 under μ. -/
theorem spatialGaussianLawWeight_jet (μ : ProbabilityMeasure (ℝ×ℝ))
    (A : ℝ) (hA : 0<A) (f : ℝ×ℝ→ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ×ℝ))) (i : Fin 6) :
    spatialTestJet (spatialGaussianLawWeight μ A f) i=
      spatialWeightedConvolution (μ : Measure (ℝ×ℝ)) (spatialGaussianJet A i) f := by
  have he : spatialGaussianLawWeight μ A f=
      spatialWeightedConvolution (μ : Measure (ℝ×ℝ)) (spatialGaussianTensor A 0 0) f := by
    unfold spatialGaussianLawWeight spatialWeightedConvolution
    rw [←spatialGaussianKernel_eq_tensor A hA]
  rw [he]
  have hx : partialX (spatialWeightedConvolution (μ : Measure (ℝ×ℝ)) (spatialGaussianTensor A 0 0) f)=
      spatialWeightedConvolution (μ : Measure (ℝ×ℝ)) (spatialGaussianTensor A 1 0) f :=
    spatialGaussianTensor_convolution_partialX _ A hA f hfm hfi 0 0
  have hy : partialY (spatialWeightedConvolution (μ : Measure (ℝ×ℝ)) (spatialGaussianTensor A 0 0) f)=
      spatialWeightedConvolution (μ : Measure (ℝ×ℝ)) (spatialGaussianTensor A 0 1) f :=
    spatialGaussianTensor_convolution_partialY _ A hA f hfm hfi 0 0
  fin_cases i
  · rfl
  · exact spatialGaussianTensor_convolution_partialX _ A hA f hfm hfi 0 0
  · exact spatialGaussianTensor_convolution_partialY _ A hA f hfm hfi 0 0
  · change partialX (partialX (spatialWeightedConvolution _ (spatialGaussianTensor A 0 0) f))=_
    rw [hx]
    exact spatialGaussianTensor_convolution_partialX _ A hA f hfm hfi 1 0
  · change partialY (partialX (spatialWeightedConvolution _ (spatialGaussianTensor A 0 0) f))=_
    rw [hx]
    exact spatialGaussianTensor_convolution_partialY _ A hA f hfm hfi 1 0
  · change partialY (partialY (spatialWeightedConvolution _ (spatialGaussianTensor A 0 0) f))=_
    rw [hy]
    exact spatialGaussianTensor_convolution_partialY _ A hA f hfm hfi 0 1

/-- Global L1 budgets for all genuine spatial jets through order2. -/
theorem spatialGaussianLawWeight_jet_uniform_L1 (lo : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀(μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ),lo≤A→
      ∀f : ℝ×ℝ→ℝ,Measurable f→Integrable f (μ : Measure (ℝ×ℝ))→∀i : Fin 6,
      Integrable (spatialTestJet (spatialGaussianLawWeight μ A f) i) volume ∧
        (∫z,‖spatialTestJet (spatialGaussianLawWeight μ A f) i z‖)≤
          B*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ))) := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianJet_uniform_L1_bound lo hlo
  refine ⟨B,hB,?_⟩
  intro μ A hA f hfm hfi i
  rw [spatialGaussianLawWeight_jet μ A (hlo.trans_le hA) f hfm hfi i]
  have hk:=hb A hA i
  have hh:=spatialWeightedConvolution_integrable_norm_le (μ : Measure (ℝ×ℝ)) _ f
    ((spatialGaussianJet_measurable i).comp (measurable_const.prodMk measurable_id)) hk.1 hfm hfi
  exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right hk.2 (integral_nonneg (fun _=>norm_nonneg _)))⟩

end
end LSV
