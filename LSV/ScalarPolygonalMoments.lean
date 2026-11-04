import LSV.ScalarPolygonalPath
import LSV.ScalarEulerIncrementMGF

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Elementary two-sided exponential control of the fourth power. -/
theorem fourth_power_le_two_exp (x : ℝ) :
    x^4≤24*(Real.exp x+Real.exp (-x)) := by
  have hp := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
  norm_num at hp
  rw [← abs_pow,abs_of_nonneg (by positivity : 0≤x^4)] at hp
  have he : Real.exp |x|≤Real.exp x+Real.exp (-x) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  linarith

theorem fourth_lintegral_of_exp_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : Measurable X) (q B : ℝ) (hq : 0<q) (hB : 0≤B)
    (hp : (∫⁻ z,ENNReal.ofReal (Real.exp (q*X z)) ∂μ)≤ENNReal.ofReal B)
    (hm : (∫⁻ z,ENNReal.ofReal (Real.exp (-q*X z)) ∂μ)≤ENNReal.ofReal B) :
    (∫⁻ z,ENNReal.ofReal ((X z)^4) ∂μ)≤ENNReal.ofReal (48*B/q^4) := by
  have he (z : Ω) : (X z)^4≤(24/q^4)*(Real.exp (q*X z)+Real.exp (-q*X z)) := by
    have hb := fourth_power_le_two_exp (q*X z)
    rw [mul_pow] at hb
    have hq4 : 0<q^4 := pow_pos hq _
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hq4).mpr
    convert hb using 1 <;> ring
  calc (∫⁻ z,ENNReal.ofReal ((X z)^4) ∂μ)
      ≤∫⁻ z,ENNReal.ofReal ((24/q^4)*(Real.exp (q*X z)+Real.exp (-q*X z))) ∂μ :=
        lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (he z))
    _ = ENNReal.ofReal (24/q^4)*
        ((∫⁻ z,ENNReal.ofReal (Real.exp (q*X z)) ∂μ)+
         (∫⁻ z,ENNReal.ofReal (Real.exp (-q*X z)) ∂μ)) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0≤24/q^4),
        ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      rw [lintegral_const_mul _ (by fun_prop),lintegral_add_left (by fun_prop)]
    _ ≤ ENNReal.ofReal (24/q^4)*(ENNReal.ofReal B+ENNReal.ofReal B) :=
      mul_le_mul' le_rfl (add_le_add hp hm)
    _ = ENNReal.ofReal (48*B/q^4) := by
      rw [← ENNReal.ofReal_add hB hB,
        ← ENNReal.ofReal_mul (by positivity : 0≤24/q^4)]
      congr 1
      ring


namespace OriginalLSVCoefficientValues

theorem scalarEuler_polygonal_increment_mgf (d : OriginalLSVCoefficientValues)
    (N : ℕ) (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ)
    (s t r : ℝ) (hs : 0≤s) (hst : s≤t) (ht : t≤(N:ℝ)*h) :
    (∫⁻ z,ENNReal.ofReal (Real.exp (r*(scalarPolygonal N h z t-scalarPolygonal N h z s)))
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))≤
      ENNReal.ofReal (Real.exp (d.amax/2*(r^2+|r|)*(t-s))) := by
  let w := fun k=>scalarGridRamp k (t/h)-scalarGridRamp k (s/h)
  have hw := scalarPolygonal_weights N h hh s t hs hst ht
  have he (z : ℕ → ℝ) : scalarPolygonal N h z t-scalarPolygonal N h z s=
      scalarWeightedIncrement w N z := scalarPolygonal_sub N h z s t
  simp_rw [he]
  apply (d.scalarEuler_weighted_increment_mgf h hh μ₀ w r N).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hA : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  calc (∑ k∈Finset.range N,((r*w k)^2+|r*w k|)/2*(h*d.amax))
      ≤∑ k∈Finset.range N,((r^2+|r|)/2*(h*d.amax))*w k := by
        apply Finset.sum_le_sum
        intro k hk
        have hwk : 0≤w k ∧ w k≤1 := hw.1 k
        have hw2 : (w k)^2≤w k := by nlinarith [hwk.1,hwk.2]
        have hrw := mul_le_mul_of_nonneg_left hw2 (sq_nonneg r)
        rw [mul_pow,abs_mul,abs_of_nonneg hwk.1]
        have hz := mul_le_mul_of_nonneg_right hrw (mul_nonneg hh.le hA)
        nlinarith
    _ = d.amax/2*(r^2+|r|)*(t-s) := by
      rw [← Finset.mul_sum]
      change _ * (∑ k∈Finset.range N,(scalarGridRamp k (t/h)-scalarGridRamp k (s/h)))=_
      rw [hw.2.1]
      field_simp

/-- Fourth moment control uniform in the mesh, with no moment of the initial law.
The constant is explicit and depends only on a_max and the time horizon. -/
theorem scalarEuler_polygonal_fourth_moment (d : OriginalLSVCoefficientValues)
    (N : ℕ) (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ)
    (s t : ℝ) (hs : 0≤s) (hst : s≤t) (ht : t≤(N:ℝ)*h) (htT : t≤d.T) :
    (∫⁻ z,ENNReal.ofReal ((scalarPolygonal N h z t-scalarPolygonal N h z s)^4)
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))≤
      ENNReal.ofReal (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*(t-s)^2) := by
  rcases eq_or_lt_of_le hst with heq|hlt
  · subst t; simp
  have hδ : 0<t-s := sub_pos.mpr hlt
  have hroot : 0<Real.sqrt (t-s) := Real.sqrt_pos.2 hδ
  let r := (Real.sqrt (t-s))⁻¹
  let B := Real.exp (d.amax/2*(1+Real.sqrt d.T))
  have hr : 0<r := inv_pos.mpr hroot
  have hr2 : r^2*(t-s)=1 := by
    dsimp [r]
    rw [inv_pow,Real.sq_sqrt hδ.le,inv_mul_cancel₀ hδ.ne']
  have hr1 : r*(t-s)=Real.sqrt (t-s) := by
    dsimp [r]
    field_simp
    nlinarith [Real.sq_sqrt hδ.le]
  have hA : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  have hb (u : ℝ) (hu2 : u^2=r^2) (huabs : |u|=r) :
      d.amax/2*(u^2+|u|)*(t-s)≤d.amax/2*(1+Real.sqrt d.T) := by
    rw [hu2,huabs]
    calc d.amax/2*(r^2+r)*(t-s)=d.amax/2*(1+Real.sqrt (t-s)) := by
          rw [mul_assoc,add_mul,hr2,hr1]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_right (Real.sqrt_le_sqrt (show t-s≤d.T by linarith)) 1) (by positivity)
  have hp := (d.scalarEuler_polygonal_increment_mgf N h hh μ₀ s t r hs hst ht).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hb r rfl (abs_of_pos hr))))
  have hm := (d.scalarEuler_polygonal_increment_mgf N h hh μ₀ s t (-r) hs hst ht).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (hb (-r) (by ring) (by rw [abs_neg,abs_of_pos hr]))))
  have hX : Measurable (fun z : ℕ → ℝ=>scalarPolygonal N h z t-scalarPolygonal N h z s) :=
    (((scalarPolygonal_joint_continuous N h).comp
      (continuous_id.prodMk continuous_const)).sub
      ((scalarPolygonal_joint_continuous N h).comp
      (continuous_id.prodMk continuous_const))).measurable
  have hf := fourth_lintegral_of_exp_bounds
    (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) _ hX r B hr (Real.exp_pos _).le hp hm
  convert hf using 1
  congr 1
  have hr4 : r^4*(t-s)^2=1 := by nlinarith [sq_nonneg (r^2*(t-s)-1)]
  apply (eq_div_iff (ne_of_gt (pow_pos hr 4))).mpr
  change 48*B*(t-s)^2*r^4=48*B
  calc 48*B*(t-s)^2*r^4=48*B*(r^4*(t-s)^2) := by ring
    _ = 48*B := by rw [hr4,mul_one]

/-- The same bound for the laws on C([0,T],R), for every pair of times. -/
theorem scalarEulerContinuousLaw_fourth_moment (d : OriginalLSVCoefficientValues)
    (N : ℕ) (h : ℝ) (hh : 0<h) (hcover : d.T≤(N:ℝ)*h) (μ₀ : ProbabilityMeasure ℝ)
    (s t : Icc (0:ℝ) d.T) :
    (∫⁻ z,ENNReal.ofReal ((z t-z s)^4)
      ∂(d.scalarEulerContinuousLaw N h μ₀ : Measure C(Icc (0:ℝ) d.T,ℝ)))≤
      ENNReal.ofReal (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*(t.1-s.1)^2) := by
  change (∫⁻ z,ENNReal.ofReal ((z t-z s)^4)
    ∂((d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)).map
      (scalarPolygonalPath d.T N h)))≤_
  rw [lintegral_map (by fun_prop) (scalarPolygonalPath_measurable _ _ _)]
  rcases le_total s.1 t.1 with hst|hts
  · exact d.scalarEuler_polygonal_fourth_moment N h hh μ₀ s t s.property.1 hst
      (t.property.2.trans hcover) t.property.2
  · have he := d.scalarEuler_polygonal_fourth_moment N h hh μ₀ t s t.property.1 hts
      (s.property.2.trans hcover) s.property.2
    convert he using 1
    · congr 1; funext z; congr 1; dsimp [scalarPolygonalPath]; ring
    · congr 1; ring

end OriginalLSVCoefficientValues
end
end LSV
