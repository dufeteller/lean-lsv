import LSV.ScalarPathBracketTime
import LSV.ScalarNaturalPathFiltration

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- On [0,T] the compensator uses exactly the book's coefficient; its
auxiliary time extension has disappeared. -/
theorem scalarPathBracket_eq_integral_original (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarPathBracket hT t z=∫ s in Ioc 0 t.1,d.a (s,z (scalarTimeClamp d.T hT s)) := by
  simp only [scalarPathBracket,scalarPathAction,mul_one,← mul_assoc,
    show (2:ℝ)*(1/2)=1 by norm_num,one_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp only [extendedFactorDiffusion,ite_eq_left (show s∈Icc 0 d.T from ⟨hs.1.le,hs.2.trans t.2.2⟩)]

theorem scalarPathBracket_past (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) : ScalarPathPast t (d.scalarPathBracket hT t) := by
  intro z w hw
  unfold scalarPathBracket scalarPathAction
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsc : (scalarTimeClamp d.T hT s).1=s := scalarTimeClamp_value d.T hT s ⟨hs.1.le,hs.2.trans t.2.2⟩
  rw [hw (scalarTimeClamp d.T hT s) (by rw [hsc]; exact hs.2)]

theorem scalarPathCompensated_past (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) : ScalarPathPast t (d.scalarPathCompensated hT t) := by
  intro z w hw
  unfold scalarPathCompensated
  rw [hw t le_rfl,hw ⟨0,⟨le_rfl,hT⟩⟩ t.2.1,d.scalarPathBracket_past hT t z w hw]

theorem scalarPathSquareCompensated_past (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) : ScalarPathPast t (d.scalarPathSquareCompensated hT t) := by
  intro z w hw
  unfold scalarPathSquareCompensated
  rw [d.scalarPathCompensated_past hT t z w hw,d.scalarPathBracket_past hT t z w hw]

theorem scalarPathBracket_zero (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (z : C(Icc (0:ℝ) d.T,ℝ)) : d.scalarPathBracket hT ⟨0,⟨le_rfl,hT⟩⟩ z=0 := by
  simp [scalarPathBracket,scalarPathAction]

theorem scalarPathCompensated_zero (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (z : C(Icc (0:ℝ) d.T,ℝ)) : d.scalarPathCompensated hT ⟨0,⟨le_rfl,hT⟩⟩ z=0 := by
  simp [scalarPathCompensated,d.scalarPathBracket_zero]

theorem scalarPathBracket_monotone (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (z : C(Icc (0:ℝ) d.T,ℝ)) : Monotone (fun t=>d.scalarPathBracket hT t z) := by
  intro s t hst
  let f := fun u=>extendedFactorDiffusion d.T d.amin d.a (u,z (scalarTimeClamp d.T hT u))
  have hf : Measurable f :=
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable).comp
      (measurable_id.prodMk (by fun_prop))
  have hb (u : ℝ) : 0≤f u ∧ |f u|≤d.amax := by
    have he := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
      (u,z (scalarTimeClamp d.T hT u))
    have hp := d.amin_pos.le.trans he.1
    exact ⟨hp,by rw [abs_of_nonneg hp]; exact he.2⟩
  have hi : IntegrableOn f (Ioc 0 t.1) volume := by
    apply Integrable.mono' (integrable_const d.amax) hf.aestronglyMeasurable
    exact ae_of_all _ (fun u=>(hb u).2)
  have he := setIntegral_mono_set hi (ae_of_all _ (fun u=>(hb u).1))
    (ae_of_all _ (fun u hu=>⟨hu.1,hu.2.trans hst⟩) : Ioc 0 s.1≤ᵐ[volume] Ioc 0 t.1)
  simpa only [scalarPathBracket,scalarPathAction,mul_one,← mul_assoc,
    show (2:ℝ)*(1/2)=1 by norm_num,one_mul] using he

end OriginalLSVCoefficientValues
end
end LSV
