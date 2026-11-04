import LSV.OriginalLocalVarianceStability

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The diffusion coefficient sqrt(a) has a different Lipschitz factor
from a. Uniform ellipticity supplies exactly the factor 1/(2 sqrt(amin)). -/
theorem elliptic_sqrt_difference_bound (u v amin : ℝ) (hm : 0<amin)
    (hu : amin≤u) (hv : amin≤v) :
    |Real.sqrt u-Real.sqrt v|≤|u-v|/(2*Real.sqrt amin) := by
  have hs := Real.sqrt_pos.mpr hm
  have hsu := Real.sq_sqrt (hm.le.trans hu)
  have hsv := Real.sq_sqrt (hm.le.trans hv)
  have hlow : 2*Real.sqrt amin≤Real.sqrt u+Real.sqrt v := by
    linarith [Real.sqrt_le_sqrt hu,Real.sqrt_le_sqrt hv]
  have hfac : |u-v|=|Real.sqrt u-Real.sqrt v| *(Real.sqrt u+Real.sqrt v) := by
    have he : u-v=(Real.sqrt u-Real.sqrt v)*(Real.sqrt u+Real.sqrt v) := by nlinarith
    rw [he,abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [hfac]
  exact mul_le_mul_of_nonneg_left hlow (abs_nonneg _)

theorem elliptic_sqrt_difference_square (u v amin : ℝ) (hm : 0<amin)
    (hu : amin≤u) (hv : amin≤v) :
    (Real.sqrt u-Real.sqrt v)^2≤(u-v)^2/(4*amin) := by
  have h := elliptic_sqrt_difference_bound u v amin hm hu hv
  have hs : 0<Real.sqrt amin := Real.sqrt_pos.mpr hm
  have hh := (le_div_iff₀ (show 0<2*Real.sqrt amin by positivity)).mp h
  have hsq := mul_self_le_mul_self (by positivity : (0:ℝ)≤|Real.sqrt u-Real.sqrt v| *(2*Real.sqrt amin)) hh
  rw [← sq,← sq] at hsq
  simp only [mul_pow,sq_abs,Real.sq_sqrt hm.le] at hsq
  apply (le_div_iff₀ (by positivity : (0:ℝ)<4*amin)).mpr
  nlinarith

/-- Deterministic comparison at two spatial positions, with the drift's 1/2
and the elliptic factor kept separate. The error is evaluated at y only. -/
theorem scalar_coefficient_squared_errors (an a : ℝ → ℝ) (amin K e x y : ℝ)
    (hm : 0<amin) (hK : 0≤K) (he : 0≤e)
    (haN : amin≤an x) (ha : amin≤a y)
    (hlip : |an x-an y|≤K*|x-y|) (herr : |an y-a y|≤e) :
    (-an x/2+a y/2)^2≤(K^2*(x-y)^2+e^2)/2 ∧
    (Real.sqrt (an x)-Real.sqrt (a y))^2≤(K^2*(x-y)^2+e^2)/(2*amin) := by
  have hd : |an x-a y|≤K*|x-y|+e :=
    (abs_sub_le (an x) (an y) (a y)).trans (add_le_add hlip herr)
  have hs := mul_self_le_mul_self (abs_nonneg _) hd
  have hD : (an x-a y)^2≤2*(K^2*(x-y)^2+e^2) := by
    rw [← sq,← sq,sq_abs] at hs
    nlinarith [sq_nonneg (K*|x-y|-e),sq_abs (x-y)]
  constructor
  · nlinarith
  · have hb := elliptic_sqrt_difference_square (an x) (a y) amin hm haN ha
    apply hb.trans
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<4*amin) (by positivity : (0:ℝ)<2*amin)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hD hm.le]

/-- The concrete approximation yields both SDE coefficient errors, with one
null set of times and a measurable error whose squared time integral tends to
zero. This theorem concerns coefficients; it does not assume or construct an SDE. -/
theorem original_scalar_coefficients_stability
    (T amin amax K : ℝ) (hmin : 0<amin) (hab : amin≤amax) (hK : 0≤K)
    (a D DD : ℝ × ℝ → ℝ) (ham : Measurable a) (hDm : Measurable D) (hDDm : Measurable DD)
    (ha : ∀ t∈Icc 0 T, ∀ x, amin≤a (t,x) ∧ a (t,x)≤amax)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x => a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 T), Continuous (fun x => a (t,x)))
    (L : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∃ e : ℕ → ℝ → ℝ,
      (∀ n, Measurable (e n)) ∧ (∀ n t, 0≤e n t) ∧
      Tendsto (fun n => ∫ t in Icc 0 T, e n t^2) atTop (𝓝 0) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ n x y, |y|≤L →
        (-(originalLocalVarianceApproximation T amin n a (t,x))/2+a (t,y)/2)^2≤
          (C^2*(x-y)^2+e n t^2)/2 ∧
        (Real.sqrt (originalLocalVarianceApproximation T amin n a (t,x))-Real.sqrt (a (t,y)))^2≤
          (C^2*(x-y)^2+e n t^2)/(2*amin) := by
  obtain ⟨hs,-,hval,⟨C,hC,hder⟩,-⟩ := originalLocalVarianceApproximation_properties
    T amin amax K hmin hab hK a D DD ham hDm hDDm ha hb hsec
  obtain ⟨e,hme,he,herror,htend⟩ := originalLocalVarianceApproximation_stability_error
    T amin amax K hmin hab hK a D DD ham hDm hDDm ha hb hsec hc L
  refine ⟨C,hC,e,hme,he,htend,?_⟩
  filter_upwards [herror,ae_restrict_mem measurableSet_Icc] with t ht htt
  intro n x y hy
  have hLip : LipschitzWith (⟨C,hC⟩:ℝ≥0) (fun z => originalLocalVarianceApproximation T amin n a (t,z)) := by
    apply lipschitzWith_of_nnnorm_deriv_le
      (((hs n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    intro z
    apply NNReal.coe_le_coe.mp
    change ‖deriv (fun s => originalLocalVarianceApproximation T amin n a (t,s)) z‖≤C
    rw [Real.norm_eq_abs]
    have hd := hder n t z
    linarith [abs_nonneg (deriv (deriv (fun s => originalLocalVarianceApproximation T amin n a (t,s))) z)]
  apply scalar_coefficient_squared_errors _ _ amin C (e n t) x y hmin hC (he n t)
    (hval n (t,x)).1 (ha t htt y).1 _ (ht n y hy)
  simpa only [Real.dist_eq,NNReal.coe_mk] using! hLip.dist_le_mul x y

end
end LSV
