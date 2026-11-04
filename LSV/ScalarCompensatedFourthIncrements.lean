import LSV.ScalarQuadraticResidualMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Increment fourth moments of the compensated coordinate, deduced from
coordinate increments. Only increments, never the initial state, are integrated. -/
theorem scalarPathCompensated_increment_fourth_moments
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hA : ∀ t,Continuous (d.scalarPathBracket hT t))
    (hM : ∀ t,Continuous (d.scalarPathCompensated hT t))
    (C : ℝ) (hC : 0≤C)
    (hinc : ∀ s t : Icc (0:ℝ) d.T,
      (∫⁻ z,ENNReal.ofReal ((z t-z s)^4) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
        ENNReal.ofReal (C*(t.1-s.1)^2)) :
    ∃ K : ℝ, 0≤K ∧ ∀ s t : Icc (0:ℝ) d.T, s≤t →
      Integrable (fun z => (d.scalarPathCompensated hT t z-d.scalarPathCompensated hT s z)^4) (P:Measure _) ∧
      (∫ z,(d.scalarPathCompensated hT t z-d.scalarPathCompensated hT s z)^4 ∂(P:Measure _))≤K*(t.1-s.1)^2 := by
  let R := 16*(C+(d.amax/2)^4*d.T^2)+2*d.amax^2
  refine ⟨2*R+2*d.amax^2,by dsimp [R]; positivity,?_⟩
  intro s t hst
  let δ := t.1-s.1
  let A := fun z => d.scalarPathBracket hT t z-d.scalarPathBracket hT s z
  let M := fun z => d.scalarPathCompensated hT t z-d.scalarPathCompensated hT s z
  have hδ : 0≤δ := sub_nonneg.mpr hst
  have ha : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  have hab (z) : |A z|≤d.amax*δ := by
    have he := d.scalarPathBracket_time_bound hT s t z
    change |A z|≤d.amax*|δ| at he
    rwa [abs_of_nonneg hδ] at he
  have hab2 (z) : (A z)^2≤(d.amax*δ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hab z) 2
  have hA2 : Integrable (fun z => (A z)^2) (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
    apply (integrable_const ((d.amax*δ)^2)).mono' ((((hA t).sub (hA s)).aestronglyMeasurable).pow 2)
    exact ae_of_all _ (fun z => by
      change |(A z)^2|≤(d.amax*δ)^2
      simpa only [abs_pow,sq_abs] using hab2 z)
  have hAb : (∫ z,(A z)^2 ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤(d.amax*δ)^2 := by
    simpa using integral_mono hA2 (integrable_const ((d.amax*δ)^2)) hab2
  have hr := d.scalarQuadraticResidual_moments hT P hA C hC hinc s t hst
  have hR2 : Integrable (fun z => (M z^2-A z)^2) (P:Measure _) := hr.1.integrable_sq
  have hRb : (∫ z,(M z^2-A z)^2 ∂(P:Measure _))≤R*δ^2 := hr.2
  have hpoly (z) : (M z)^4≤2*(M z^2-A z)^2+2*(A z)^2 := by
    nlinarith [sq_nonneg (M z^2-2*A z)]
  have hM4 : Integrable (fun z => (M z)^4) (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
    apply ((hR2.const_mul 2).add (hA2.const_mul 2)).mono'
      ((((hM t).sub (hM s)).aestronglyMeasurable).pow 4)
    exact ae_of_all _ (fun z => by
      change |(M z)^4|≤2*(M z^2-A z)^2+2*(A z)^2
      rw [abs_of_nonneg (by positivity)]
      exact hpoly z)
  refine ⟨hM4,?_⟩
  have he := integral_mono hM4 ((hR2.const_mul 2).add (hA2.const_mul 2)) hpoly
  change (∫ z,(M z)^4 ∂(P:Measure _))≤∫ z,2*(M z^2-A z)^2+2*(A z)^2 ∂(P:Measure _) at he
  rw [integral_add (hR2.const_mul 2) (hA2.const_mul 2),integral_const_mul,integral_const_mul] at he
  change (∫ z,(M z)^4 ∂(P:Measure _))≤(2*R+2*d.amax^2)*δ^2
  nlinarith

end OriginalLSVCoefficientValues
end
end LSV
