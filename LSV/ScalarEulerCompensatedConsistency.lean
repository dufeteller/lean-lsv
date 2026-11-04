import LSV.ScalarPathBracketTime
import LSV.ScalarPathMartingaleObservationLimit
import LSV.ScalarEulerGridTimes
import LSV.ScalarEulerCompensated

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

 theorem fourth_abs_bound (x B : ℝ) (hb : |x|≤B) : x^4≤B^4 := by
  have hp := pow_le_pow_left₀ (abs_nonneg x) hb 4
  simpa only [show |x|^4=x^4 by nlinarith only [sq_abs x, sq_nonneg (x^2)]] using hp

namespace OriginalLSVCoefficientValues

/-- Both off-grid errors have concrete fourth-moment bounds. Constants depend
only on H1 and T; no moment of the initial position is needed. -/
theorem scalarEuler_compensated_consistency (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ C : ℝ,0≤C ∧ ∀ (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) (t : Icc (0:ℝ) d.T),
    (∫⁻ z,ENNReal.ofReal ((d.scalarPathBracket hT.le t
        (scalarPolygonalPath d.T (n+1) (d.scalarEulerMesh n) z)-
        d.scalarEulerBracket (d.scalarEulerMesh n) (d.scalarEulerRightIndex n t) z)^4)
      ∂(d.scalarEulerTrajectoryLaw (d.scalarEulerMesh n) μ₀:Measure (ℕ → ℝ)))≤
        ENNReal.ofReal (C*((d.scalarEulerMesh n)^2+(d.scalarEulerMesh n)^4)) ∧
    (∫⁻ z,ENNReal.ofReal ((d.scalarPathCompensated hT.le t
        (scalarPolygonalPath d.T (n+1) (d.scalarEulerMesh n) z)-
        d.scalarEulerCompensated (d.scalarEulerMesh n) (d.scalarEulerRightIndex n t) z)^4)
      ∂(d.scalarEulerTrajectoryLaw (d.scalarEulerMesh n) μ₀:Measure (ℕ → ℝ)))≤
        ENNReal.ofReal (C*((d.scalarEulerMesh n)^2+(d.scalarEulerMesh n)^4)) := by
  obtain ⟨C,hC,hcons⟩ := d.scalarEuler_original_bracket_consistency D DD K hK hD hDD hb hsec hc
  let C₀ := 48*Real.exp (d.amax/2*(1+Real.sqrt d.T))
  let B := 8*(d.amax^4+C*d.T^4)
  have hB : 0≤B := by dsimp [B]; positivity
  have hC₀ : 0≤C₀ := by dsimp [C₀]; positivity
  refine ⟨8*(C₀+B),by positivity,?_⟩
  intro μ₀ n t
  let h := d.scalarEulerMesh n
  let j := d.scalarEulerRightIndex n t
  let u := d.scalarEulerRightTime hT n t
  let poly := scalarPolygonalPath d.T (n+1) h
  let μ := (d.scalarEulerTrajectoryLaw h μ₀:Measure (ℕ → ℝ))
  have hh : 0<h := d.scalarEulerMesh_pos hT n
  have hj : j≤n+1 := (d.scalarEulerRightIndex_bounds hT n t).1
  have hu : u.1=(j:ℝ)*h := rfl
  have htu : t.1≤u.1 := (d.scalarEulerRightIndex_bounds hT n t).2.1
  have hut : u.1-t.1≤h := (d.scalarEulerRightTime_error hT n t).2
  have hpm : Measurable poly := scalarPolygonalPath_measurable _ _ _
  have hAm (v : Icc (0:ℝ) d.T) : Measurable (fun z=>d.scalarPathBracket hT.le v (poly z)) :=
    (d.scalarPathBracket_continuous hT.le D DD K hK hD hDD hb hsec hc v).measurable.comp hpm
  have hAtu : (∫⁻ z,ENNReal.ofReal ((d.scalarPathBracket hT.le t (poly z)-
      d.scalarPathBracket hT.le u (poly z))^4) ∂μ)≤ENNReal.ofReal ((d.amax*h)^4) := by
    apply (lintegral_mono (g:=fun _=>ENNReal.ofReal ((d.amax*h)^4)) _).trans_eq (by simp [μ])
    intro z
    apply ENNReal.ofReal_le_ofReal
    apply fourth_abs_bound
    have ht := d.scalarPathBracket_time_bound hT.le u t (poly z)
    rw [abs_sub_comm t.1 u.1,abs_of_nonneg (sub_nonneg.mpr htu)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hut (d.amin_pos.le.trans d.amin_le_amax))
  have hAu : (∫⁻ z,ENNReal.ofReal ((d.scalarPathBracket hT.le u (poly z)-
      d.scalarEulerBracket h j z)^4) ∂μ)≤ENNReal.ofReal (C*d.T^4*h^2) := by
    simp_rw [show ∀ z,d.scalarPathBracket hT.le u (poly z)=d.scalarEulerOriginalBracket (n+1) h u z
      from fun z=>d.scalarPathBracket_polygonal hT.le (n+1) h u z]
    apply (hcons μ₀ (n+1) j hj h hh u.2.2).trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
    · exact u.2.2
  have hAe : (∫⁻ z,ENNReal.ofReal ((d.scalarPathBracket hT.le t (poly z)-
      d.scalarEulerBracket h j z)^4) ∂μ)≤ENNReal.ofReal (B*(h^2+h^4)) := by
    have he := lintegral_fourth_add_bound μ _ _ ((hAm t).sub (hAm u))
      ((hAm u).sub (d.scalarEulerBracket_measurable h j))
      ((d.amax*h)^4) (C*d.T^4*h^2) (by positivity) (by positivity) hAtu hAu
    change (∫⁻ z,ENNReal.ofReal (((d.scalarPathBracket hT.le t (poly z)-d.scalarPathBracket hT.le u (poly z))+(d.scalarPathBracket hT.le u (poly z)-d.scalarEulerBracket h j z))^4) ∂μ)≤_ at he
    simp only [sub_add_sub_cancel] at he
    apply he.trans (ENNReal.ofReal_le_ofReal _)
    dsimp [B]
    nlinarith [mul_nonneg (show 0≤d.amax^4 by positivity) (sq_nonneg h),
      mul_nonneg (mul_nonneg hC (show 0≤d.T^4 by positivity)) (show 0≤h^4 by positivity)]
  have hXe : (∫⁻ z,ENNReal.ofReal (((poly z) t-(poly z) u)^4) ∂μ)≤ENNReal.ofReal (C₀*h^2) := by
    have he := d.scalarEuler_polygonal_fourth_moment (n+1) h hh μ₀ t u t.2.1 htu
      (u.2.2.trans_eq (d.scalarEulerMesh_covers n).symm) u.2.2
    have hneg (x y : ℝ) : (x-y)^4=(y-x)^4 := by ring
    simp_rw [hneg ((poly _) t) ((poly _) u)]
    apply he.trans (ENNReal.ofReal_le_ofReal _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr htu) hut 2) hC₀
  have hAhalf : (∫⁻ z,ENNReal.ofReal (((d.scalarPathBracket hT.le t (poly z)-
      d.scalarEulerBracket h j z)/2)^4) ∂μ)≤ENNReal.ofReal (B*(h^2+h^4)) := by
    apply (lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (show (_/2)^4≤(_ :ℝ)^4 by
      rw [div_pow]; norm_num; nlinarith [show 0≤(d.scalarPathBracket hT.le t (poly z)-d.scalarEulerBracket h j z)^4 by positivity]))).trans hAe
  have hM := lintegral_fourth_add_bound μ _ _
    ((by fun_prop : Measurable (fun z:C(Icc (0:ℝ) d.T,ℝ)=>z t-z u)).comp hpm)
    (((hAm t).sub (d.scalarEulerBracket_measurable h j)).div_const 2)
    (C₀*h^2) (B*(h^2+h^4)) (by positivity) (by positivity) hXe hAhalf
  have hMform (z : ℕ → ℝ) : d.scalarPathCompensated hT.le t (poly z)-d.scalarEulerCompensated h j z=
      (poly z t-poly z u)+(d.scalarPathBracket hT.le t (poly z)-d.scalarEulerBracket h j z)/2 := by
    rw [d.scalarEulerCompensated_eq]
    unfold scalarPathCompensated
    have h0 : (poly z) ⟨0,⟨le_rfl,hT.le⟩⟩=z 0 := by
      change scalarPolygonal (n+1) h z 0=z 0
      simpa using scalarPolygonal_grid (n+1) 0 (Nat.zero_le _) h hh.ne' z
    have hjz : poly z u=z j := scalarPolygonal_grid (n+1) j hj h hh.ne' z
    rw [h0,hjz]; ring
  constructor
  · apply hAe.trans (ENNReal.ofReal_le_ofReal _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  · change (∫⁻ z,ENNReal.ofReal ((d.scalarPathCompensated hT.le t (poly z)-d.scalarEulerCompensated h j z)^4) ∂μ)≤_
    simp_rw [hMform]
    apply hM.trans (ENNReal.ofReal_le_ofReal _)
    nlinarith [mul_nonneg hC₀ (show 0≤h^4 by positivity)]

end OriginalLSVCoefficientValues
end
end LSV
