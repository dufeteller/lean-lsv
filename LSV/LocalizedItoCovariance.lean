import LSV.LocalizedItoAlgebra

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem integral_square_sub_polarization {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ω,(f ω-g ω)^2 ∂μ)=(∫ω,(f ω)^2 ∂μ)+(∫ω,(g ω)^2 ∂μ)-2*(∫ω,f ω*g ω ∂μ) := by
  have he (ω : Ω) : (f ω-g ω)^2=(f ω)^2+(g ω)^2-2*(f ω*g ω):=by ring
  simp_rw [he]
  have h1:=integral_sub (hf.integrable_sq.add hg.integrable_sq)
    ((hf.integrable_mul hg).const_mul 2)
  have h2:=integral_add hf.integrable_sq hg.integrable_sq
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply] at h1 h2
  rw [h1,h2,integral_const_mul]

namespace OriginalLSVCoefficientValues

/-- Bilinear Itô isometry for the finite-energy completion. This is an
expectation identity; the pathwise quadratic covariation is a separate claim. -/
theorem IsFiniteEnergyItoIntegral.covariance_identity
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W G K)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    (∫ω,J t ω*K t ω ∂μ)=∫ω,(∫s in Ioc 0 t.1,F s ω*G s ω) ∂μ := by
  have hF:=timeLaw_memLp_prefix μ d.T t.1 t.2.2 F hJ.integrand_memLp
  have hG:=timeLaw_memLp_prefix μ d.T t.1 t.2.2 G hK.integrand_memLp
  have hleft:=integral_square_sub_polarization μ (J t) (K t)
    (hJ.integral_memLp t) (hK.integral_memLp t)
  have hright:=integral_square_sub_polarization (μ.prod (volume.restrict (Ioc 0 t.1)))
    (fun w : Ω × ℝ=>F w.2 w.1) (fun w : Ω × ℝ=>G w.2 w.1) hF hG
  have hfg:=integral_prod (fun w : Ω × ℝ=>(F w.2 w.1-G w.2 w.1)^2) (hF.sub hG).integrable_sq
  have hf:=integral_prod (fun w : Ω × ℝ=>(F w.2 w.1)^2) hF.integrable_sq
  have hg:=integral_prod (fun w : Ω × ℝ=>(G w.2 w.1)^2) hG.integrable_sq
  have hm:=integral_prod (fun w : Ω × ℝ=>F w.2 w.1*G w.2 w.1) (hF.integrable_mul hG)
  rw [hfg,hf,hg,hm] at hright
  have hd:=hJ.difference_isometry (hT:=hT) hK hW hQ hW2 t
  have hj:=hJ.isometry (hT:=hT) hW hQ hW2 t
  have hk:=hK.isometry (hT:=hT) hW hQ hW2 t
  linarith

end OriginalLSVCoefficientValues
end
end LSV
