import LSV.Classical.ActualJMomentBound
import LSV.OriginalConstructedScalarScores

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

private theorem score_fourth_sqrt_bound (C u : ℝ) (hC : 0≤C) (hu : 0≤u) :
    (2*(1+C*(1+u^2)))^(1/(2:ℝ))≤
      (2*(1+C))^(1/(2:ℝ))*(1+u) := by
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  calc
    _ ≤ Real.sqrt ((2*(1+C))*(1+u)^2) := Real.sqrt_le_sqrt (by
      nlinarith [mul_nonneg hC hu,mul_nonneg hC (sq_nonneg u)])
    _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

namespace OriginalLSVCoefficientValues

/-- The source J of every concrete growing-torus solution is bounded by
C(1+1/t). The scalar score and all conditional moments are supplied by the
actual constructed marginal and density; none is an additional hypothesis. -/
theorem classical_actual_uniform_J_budget (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : 0≤K) (D DD : ℝ × ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x))) :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,
      let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g,∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂activeTimeMeasure d.T,
        S.limitEntropyJSource L t≤C*(1+1/t) := by
  obtain ⟨_,_,hval,⟨Kd,hKd,hder⟩,_⟩ := originalLocalVarianceApproximation_properties
    d.T d.amin d.amax K d.amin_pos d.amin_le_amax hK d.a D DD
    d.a_measurable hDm hDDm d.a_bounds hb hsec
  obtain ⟨Cs,hCs,hscore⟩ := d.scalarClassicalDensity_uniform_scores hT K 4 hK
    (by norm_num) D DD hDm hDDm hb hsec
  have hab : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  obtain ⟨B,hB,hcond⟩ := d.classical_actual_uniform_conditional_budgets hT lam hlam μ₀ hi₀
    2 2 2 (by norm_num) hab
  let C0 := 3*(Kd^2+d.amax^2)/d.amin
  have hC0 : 0≤C0 := div_nonneg (by positivity) d.amin_pos.le
  refine ⟨C0*B^(1/(2:ℝ))*(2*(1+Cs))^(1/(2:ℝ)),
    mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hB _)) (Real.rpow_nonneg (by positivity) _),?_⟩
  intro n
  dsimp only
  intro S L
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  have hcoeff : g.a=(fun z=>originalLocalVarianceApproximation d.T d.amin n d.a
      (z.1,z.2-driftTorusRadius n)) := (d.scalarWeakInput_identification hT n lam hlam.le μ₀).1
  have ha (t x : ℝ) : d.amin≤g.a (t,x) ∧ g.a (t,x)≤d.amax := by
    rw [hcoeff]
    exact hval n (t,x-driftTorusRadius n)
  have hax (t x : ℝ) : |partialY g.a (t,x)|≤Kd := by
    rw [← (smooth_slice_derivative_y g.a g.smooth_a t x).deriv]
    rw [hcoeff]
    change |deriv (fun y=>originalLocalVarianceApproximation d.T d.amin n d.a (t,y-driftTorusRadius n)) x|≤Kd
    rw [deriv_comp_sub_const (fun y=>originalLocalVarianceApproximation d.T d.amin n d.a (t,y))
      (driftTorusRadius n) x]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hder n t (x-driftTorusRadius n))
  filter_upwards [hcond n S L,ae_restrict_mem measurableSet_Ioc] with t hct ht
  dsimp only at hct
  have hk0 : ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),0≤S.limitEntropyKField L (t,x) :=
    hct.2.2.2.2.1
  have hiK : Integrable (fun x=>g.q (t,x)*(S.limitEntropyKField L (t,x))^2)
      (volume.restrict (Icc 0 g.initial.Lx)) := by
    have hh := hct.2.2.2.2.2.2.1
    change Integrable (fun x=>g.q (t,x)*(S.limitEntropyKField L (t,x))^(2:ℝ))
      (volume.restrict (Icc 0 g.initial.Lx)) at hh
    simpa only [Real.rpow_two] using hh
  have hbK : (∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(S.limitEntropyKField L (t,x))^2)≤B := by
    have hh := hct.2.2.2.2.2.2.2.2
    change (∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(S.limitEntropyKField L (t,x))^(2:ℝ))≤B at hh
    simpa only [Real.rpow_two] using hh
  have hbs : (∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(g.qx (t,x)/g.q (t,x))^4)≤
      Cs*(1+(1/t)^2) := by
    have hh := hscore n lam hlam.le μ₀ t ht
    norm_num only [show (4:ℝ)/2=2 by norm_num,Real.rpow_two] at hh
    have hfour (u : ℝ) : |u|^4=u^4 := by
      rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs,← pow_mul]
    simp only [Real.rpow_ofNat,ClassicalPeriodicScalarDensity.score,hfour] at hh
    exact hh
  have hj := (S.actual_J_bound_from_moments hg L t ⟨ht.1.le,ht.2⟩ d.amin d.amax Kd
    d.amin_pos (ha t) (hax t) hk0 hiK).2
  have hkint : 0≤∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(S.limitEntropyKField L (t,x))^2 :=
    integral_nonneg (fun x=>mul_nonneg (g.positive_q t ⟨ht.1.le,ht.2⟩ x).le (sq_nonneg _))
  have hsint : 0≤∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(g.qx (t,x)/g.q (t,x))^4 :=
    integral_nonneg (fun x=>mul_nonneg (g.positive_q t ⟨ht.1.le,ht.2⟩ x).le (by positivity))
  have hrootK := Real.rpow_le_rpow hkint hbK (by norm_num : 0≤1/(2:ℝ))
  have hrootS := (Real.rpow_le_rpow (by positivity : 0≤2*(1+∫ x in Icc 0 g.initial.Lx,
      g.q (t,x)*(g.qx (t,x)/g.q (t,x))^4))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hbs) (by norm_num))
    (by norm_num : 0≤1/(2:ℝ))).trans
      (score_fourth_sqrt_bound Cs (1/t) hCs.le (one_div_nonneg.mpr ht.1.le))
  have hprod := mul_le_mul hrootK hrootS (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg hB _)
  exact hj.trans (by
    convert mul_le_mul_of_nonneg_left hprod hC0 using 1 <;> ring)

end OriginalLSVCoefficientValues
end
end LSV
