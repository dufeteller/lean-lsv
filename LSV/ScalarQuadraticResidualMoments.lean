import LSV.ScalarEulerMartingaleLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

theorem memLp_two_of_lintegral_sq_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : Measurable X) (C : ℝ) (hC : 0≤C)
    (hb : (∫⁻ z,ENNReal.ofReal ((X z)^2) ∂μ)≤ENNReal.ofReal C) :
    MemLp X 2 μ ∧ (∫ z,(X z)^2 ∂μ)≤C := by
  have hi : Integrable (fun z=>(X z)^2) μ := by
    refine ⟨(hX.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs,abs_pow,sq_abs]
    exact lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun z=>sq_nonneg _))] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hb

namespace OriginalLSVCoefficientValues

def scalarQuadraticResidual (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (s t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (d.scalarPathCompensated hT t z-d.scalarPathCompensated hT s z)^2-
    (d.scalarPathBracket hT t z-d.scalarPathBracket hT s z)

/-- Uniform L2 control of the quadratic residual is inherited from fourth
moments of coordinate increments and the deterministic bound on a. -/
theorem scalarQuadraticResidual_moments (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hA : ∀ t,Continuous (d.scalarPathBracket hT t))
    (C : ℝ) (hC : 0≤C)
    (hinc : ∀ s t : Icc (0:ℝ) d.T,
      (∫⁻ z,ENNReal.ofReal ((z t-z s)^4) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2))
    (s t : Icc (0:ℝ) d.T) (hst : s≤t) :
    MemLp (d.scalarQuadraticResidual hT s t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
    (∫ z,(d.scalarQuadraticResidual hT s t z)^2 ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
      (16*(C+(d.amax/2)^4*d.T^2)+2*d.amax^2)*(t.1-s.1)^2 := by
  let δ := t.1-s.1
  have hδ : 0≤δ := sub_nonneg.mpr hst
  have hδT : δ≤d.T := by dsimp [δ]; linarith [s.2.1,t.2.2]
  have ha : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  have hAb (z : C(Icc (0:ℝ) d.T,ℝ)) : |d.scalarPathBracket hT t z-d.scalarPathBracket hT s z|≤d.amax*δ := by
    have he := d.scalarPathBracket_time_bound hT s t z
    change _≤d.amax*|δ| at he
    rwa [abs_of_nonneg hδ] at he
  have hA2 : (∫⁻ z,ENNReal.ofReal ((d.scalarPathBracket hT t z-d.scalarPathBracket hT s z)^2)
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤ENNReal.ofReal ((d.amax*δ)^2) := by
    apply (lintegral_mono (g:=fun _=>ENNReal.ofReal ((d.amax*δ)^2)) _).trans_eq (by simp)
    intro z
    apply ENNReal.ofReal_le_ofReal
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hAb z) 2
  have hA4 : (∫⁻ z,ENNReal.ofReal (((d.scalarPathBracket hT t z-d.scalarPathBracket hT s z)/2)^4)
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤ENNReal.ofReal ((d.amax*δ/2)^4) := by
    apply (lintegral_mono (g:=fun _=>ENNReal.ofReal ((d.amax*δ/2)^4)) _).trans_eq (by simp)
    intro z
    apply ENNReal.ofReal_le_ofReal
    apply fourth_abs_bound
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (hAb z) (by norm_num)
  have hMdiff (z : C(Icc (0:ℝ) d.T,ℝ)) :
      d.scalarPathCompensated hT t z-d.scalarPathCompensated hT s z=
      (z t-z s)+(d.scalarPathBracket hT t z-d.scalarPathBracket hT s z)/2 := by
    unfold scalarPathCompensated; ring
  have hM4 := lintegral_fourth_add_bound (P:Measure C(Icc (0:ℝ) d.T,ℝ))
    (fun z=>z t-z s) (fun z=>(d.scalarPathBracket hT t z-d.scalarPathBracket hT s z)/2)
    (by fun_prop) (((hA t).sub (hA s)).measurable.div_const 2)
    (C*δ^2) ((d.amax*δ/2)^4) (by positivity) (by positivity) (hinc s t) hA4
  have hM4' : (∫⁻ z,ENNReal.ofReal ((d.scalarPathCompensated hT t z-d.scalarPathCompensated hT s z)^4)
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤ENNReal.ofReal (8*(C+(d.amax/2)^4*d.T^2)*δ^2) := by
    simp_rw [hMdiff]
    apply hM4.trans (ENNReal.ofReal_le_ofReal _)
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hδT 2)
      (show 0≤(d.amax/2)^4*δ^2 by positivity)
    nlinarith
  have hm : Measurable (fun z:C(Icc (0:ℝ) d.T,ℝ)=>d.scalarPathCompensated hT t z-d.scalarPathCompensated hT s z) := by
    simp_rw [hMdiff]
    exact (by fun_prop : Measurable (fun z:C(Icc (0:ℝ) d.T,ℝ)=>z t-z s)).add
      (((hA t).sub (hA s)).measurable.div_const 2)
  apply memLp_two_of_lintegral_sq_bound _ _ ((hm.pow_const 2).sub ((hA t).sub (hA s)).measurable) _ (by positivity)
  have he := lintegral_sq_weighted_sub_bound (P:Measure C(Icc (0:ℝ) d.T,ℝ))
    (fun z=>(d.scalarPathCompensated hT t z-d.scalarPathCompensated hT s z)^2)
    (fun z=>d.scalarPathBracket hT t z-d.scalarPathBracket hT s z) (fun _=>1)
    (hm.pow_const 2) ((hA t).sub (hA s)).measurable 1
    (8*(C+(d.amax/2)^4*d.T^2)*δ^2) ((d.amax*δ)^2) (by positivity) (by positivity)
    (by simp) (by simpa only [← pow_mul] using hM4') hA2
  simp only [one_mul,mul_one,one_pow] at he
  apply he.trans_eq
  congr 1
  dsimp [δ]; ring

end OriginalLSVCoefficientValues
end
end LSV
