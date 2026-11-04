import LSV.WeakEntropyLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ae_real_div {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => f x/g x) μ :=
  (hf.aemeasurable.div hg.aemeasurable).aestronglyMeasurable

/-- A uniform a.e. coefficient bound passes to the a.e. limit. -/
theorem ae_bound_of_ae_tendsto (an : ℕ → Ω → ℝ) (a : Ω → ℝ) (C : ℝ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |an n x| ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => an n x) atTop (𝓝 (a x))) :
    ∀ᵐ x ∂μ, |a x| ≤ C := by
  filter_upwards [ae_all_iff.mpr hb,ht] with x hx htx
  exact le_of_tendsto (htx.abs) (Eventually.of_forall hx)

/-- Strong L¹ stability under varying uniformly bounded multipliers.
The common dominator needed for the second term is DERIVED as 2C|p|;
it is not an assumption on the approximating densities. -/
theorem bounded_multiplier_L1 (pn an : ℕ → Ω → ℝ) (p a : Ω → ℝ) (C : ℝ)
    (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (han : ∀ n, AEStronglyMeasurable (an n) μ) (ha : AEStronglyMeasurable a μ)
    (hC : 0 ≤ C) (hb : ∀ n, ∀ᵐ x ∂μ, |an n x| ≤ C)
    (hat : ∀ᵐ x ∂μ, Tendsto (fun n => an n x) atTop (𝓝 (a x)))
    (hpt : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => a x*p x) μ ∧
    Tendsto (fun n => ∫ x, |an n x*pn n x-a x*p x| ∂μ) atTop (𝓝 0) := by
  have hab := ae_bound_of_ae_tendsto an a C hb hat
  have hb' (n : ℕ) : ∀ᵐ x ∂μ, ‖an n x‖ ≤ C := by simpa only [Real.norm_eq_abs] using hb n
  have ha' : ∀ᵐ x ∂μ, ‖a x‖ ≤ C := by simpa only [Real.norm_eq_abs] using hab
  have hi := hp.bdd_mul ha ha'
  refine ⟨hi,?_⟩
  have hd (n : ℕ) : Integrable (fun x => |(an n x-a x)*p x|) μ := by
    have hh : Integrable (fun x => (an n x-a x)*p x) μ := by
      convert (hp.bdd_mul (han n) (hb' n)).sub hi using 1
      funext x; simp only [Pi.sub_apply]; ring
    exact hh.abs
  have htail : Tendsto (fun n => ∫ x, |(an n x-a x)*p x| ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := μ) (fun x => (2*C)*|p x|)
      (fun n => continuous_abs.comp_aestronglyMeasurable
        (show AEStronglyMeasurable (fun x => (an n x-a x)*p x) μ from ((han n).sub ha).mul hp.aestronglyMeasurable))
      (hp.abs.const_mul (2*C))
      (fun n => by
        filter_upwards [hb n,hab] with x hx hy
        simp only [Real.norm_eq_abs,abs_abs,abs_mul]
        have hsub := abs_sub (an n x) (a x)
        exact mul_le_mul_of_nonneg_right (by linarith : |an n x-a x| ≤ 2*C) (abs_nonneg _))
      (hat.mono (fun x hx => by
        have hh := ((hx.sub_const (a x)).mul_const (p x)).abs
        simpa using hh))
    simpa using ht
  have hbound (n : ℕ) : (∫ x, |an n x*pn n x-a x*p x| ∂μ) ≤
      C*(∫ x, |pn n x-p x| ∂μ)+(∫ x, |(an n x-a x)*p x| ∂μ) := by
    have hl : Integrable (fun x => |an n x*pn n x-a x*p x|) μ :=
      (((hpn n).bdd_mul (han n) (hb' n)).sub hi).abs
    have hr₁ : Integrable (fun x => C*|pn n x-p x|) μ := ((hpn n).sub hp).abs.const_mul C
    have hr₂ : Integrable (fun x => |(an n x-a x)*p x|) μ := hd n
    rw [← integral_const_mul,← integral_add hr₁ hr₂]
    apply integral_mono_ae hl (hr₁.add hr₂)
    filter_upwards [hb n] with x hx
    have he : an n x*pn n x-a x*p x = an n x*(pn n x-p x)+(an n x-a x)*p x := by ring
    rw [he]
    have hh := abs_add_le (an n x*(pn n x-p x)) ((an n x-a x)*p x)
    rw [abs_mul] at hh
    have hm := mul_le_mul_of_nonneg_right hx (abs_nonneg (pn n x-p x))
    simp only [Pi.add_apply]
    linarith
  exact squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _)) hbound
    (by simpa using (hpt.const_mul C).add htail)

/-- Division by a positive conditional denominator is continuous along the
book's extracted a.e. subsequence. This asserts no lower bound in the limit
beyond the positive denominator actually available on the fixed torus. -/
theorem conditional_ratio_ae_tendsto (An qn : ℕ → Ω → ℝ) (A q : Ω → ℝ)
    (hA : ∀ᵐ x ∂μ, Tendsto (fun n => An n x) atTop (𝓝 (A x)))
    (hq : ∀ᵐ x ∂μ, Tendsto (fun n => qn n x) atTop (𝓝 (q x)))
    (hpos : ∀ᵐ x ∂μ, 0 < q x) :
    ∀ᵐ x ∂μ, Tendsto (fun n => An n x/qn n x) atTop (𝓝 (A x/q x)) := by
  filter_upwards [hA,hq,hpos] with x hx hy hz
  exact hx.div hy (ne_of_gt hz)


/-- Bounds on a conditional moment follow from primitive variance bounds,
not from an extra hypothesis on the nonlinear quotient. -/
theorem conditional_average_bounds (p v : Ω → ℝ) (lo hi : ℝ)
    (hp : Integrable p μ) (hv : AEStronglyMeasurable v μ)
    (hpp : ∀ᵐ x ∂μ, 0 ≤ p x) (hvb : ∀ᵐ x ∂μ, lo ≤ v x ∧ v x ≤ hi)
    (hQ : 0 < ∫ x, p x ∂μ) :
    lo ≤ (∫ x, v x*p x ∂μ)/(∫ x, p x ∂μ) ∧
      (∫ x, v x*p x ∂μ)/(∫ x, p x ∂μ) ≤ hi := by
  have hb : ∀ᵐ x ∂μ, ‖v x‖ ≤ |lo|+|hi| := by
    filter_upwards [hvb] with x hx
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [le_abs_self lo,neg_abs_le lo,le_abs_self hi,neg_abs_le hi,abs_nonneg lo,abs_nonneg hi]
  have hvp := hp.bdd_mul hv hb
  constructor
  · apply (le_div_iff₀ hQ).mpr
    have hh := integral_mono_ae (hp.const_mul lo) hvp (by
      filter_upwards [hpp,hvb] with x hx hy
      exact mul_le_mul_of_nonneg_right hy.1 hx)
    rw [integral_const_mul] at hh
    exact hh
  · apply (div_le_iff₀ hQ).mpr
    have hh := integral_mono_ae hvp (hp.const_mul hi) (by
      filter_upwards [hpp,hvb] with x hx hy
      exact mul_le_mul_of_nonneg_right hy.2 hx)
    rw [integral_const_mul] at hh
    simpa only [mul_comm hi] using hh

/-- In particular a tilted conditional mean of L lies in [-B,B].
Apply the preceding theorem to the nonnegative tilted density Vp. -/
theorem conditional_average_abs_bound (p L : Ω → ℝ) (B : ℝ)
    (hp : Integrable p μ) (hL : AEStronglyMeasurable L μ)
    (hpp : ∀ᵐ x ∂μ, 0 ≤ p x) (hLb : ∀ᵐ x ∂μ, |L x| ≤ B)
    (hQ : 0 < ∫ x, p x ∂μ) :
    |(∫ x, L x*p x ∂μ)/(∫ x, p x ∂μ)| ≤ B := by
  exact abs_le.mpr (conditional_average_bounds p L (-B) B hp hL hpp
    (hLb.mono (fun x hx => abs_le.mp hx)) hQ)

/-- The book's K=M I-1 converges from its two conditional moments. -/
theorem conditional_K_ae_tendsto (Mn In : ℕ → Ω → ℝ) (M I : Ω → ℝ)
    (hM : ∀ᵐ x ∂μ, Tendsto (fun n => Mn n x) atTop (𝓝 (M x)))
    (hI : ∀ᵐ x ∂μ, Tendsto (fun n => In n x) atTop (𝓝 (I x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => Mn n x*In n x-1) atTop (𝓝 (M x*I x-1)) := by
  filter_upwards [hM,hI] with x hx hy
  exact (hx.mul hy).sub_const 1

/-- Algebraic bound for K from the compact-torus primitive bounds.
It does not require an independent uniform bound for K. -/
theorem conditional_K_abs_bound (M I vlo vhi : ℝ) (hlo : 0 < vlo)
    (hM : vlo ≤ M ∧ M ≤ vhi) (hI : 0 ≤ I ∧ I ≤ 1/vlo) :
    |M*I-1| ≤ vhi/vlo+1 := by
  have hm : 0 ≤ M := le_trans (le_of_lt hlo) hM.1
  have hhi : 0 ≤ vhi := hm.trans hM.2
  have hprod : M*I ≤ vhi/vlo := by
    have hh := mul_le_mul hM.2 hI.2 hI.1 hhi
    simpa only [mul_one_div] using hh
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hm hI.1,div_nonneg hhi (le_of_lt hlo)]


/-- Actual H source p(k²+d²): coefficient convergence is propagated through
the squares, rather than assumed for H itself. -/
theorem entropy_H_source_L1 (pn kn dn : ℕ → Ω → ℝ) (p k d : Ω → ℝ) (B : ℝ)
    (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (hkn : ∀ n, AEStronglyMeasurable (kn n) μ) (hdn : ∀ n, AEStronglyMeasurable (dn n) μ)
    (hk : AEStronglyMeasurable k μ) (hd : AEStronglyMeasurable d μ)
    (hkb : ∀ n, ∀ᵐ x ∂μ, |kn n x| ≤ B) (hdb : ∀ n, ∀ᵐ x ∂μ, |dn n x| ≤ B)
    (hkt : ∀ᵐ x ∂μ, Tendsto (fun n => kn n x) atTop (𝓝 (k x)))
    (hdt : ∀ᵐ x ∂μ, Tendsto (fun n => dn n x) atTop (𝓝 (d x)))
    (hpt : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => ((k x)^2+(d x)^2)*p x) μ ∧
    Tendsto (fun n => ∫ x, |((kn n x)^2+(dn n x)^2)*pn n x-((k x)^2+(d x)^2)*p x| ∂μ)
      atTop (𝓝 0) := by
  apply bounded_multiplier_L1 pn (fun n x => (kn n x)^2+(dn n x)^2) p
    (fun x => (k x)^2+(d x)^2) (2*B^2) hpn hp
    (fun n => (hkn n).pow 2 |>.add ((hdn n).pow 2)) ((hk.pow 2).add (hd.pow 2)) (by positivity)
  · intro n
    filter_upwards [hkb n,hdb n] with x hx hy
    rw [abs_of_nonneg (by positivity)]
    have hhx := abs_le.mp hx
    have hhy := abs_le.mp hy
    nlinarith [mul_nonneg (sub_nonneg.mpr hhx.2) (sub_nonneg.mpr hhx.1),
      mul_nonneg (sub_nonneg.mpr hhy.2) (sub_nonneg.mpr hhy.1)]
  · filter_upwards [hkt,hdt] with x hx hy
    exact (hx.pow 2).add (hy.pow 2)
  · exact hpt

/-- Primitive bounds imply a uniform bound on the coefficient of H_x. -/
theorem shape_coefficient_bound (a V M L n amax vlo vhi B : ℝ)
    (ha : 0 ≤ a ∧ a ≤ amax) (hv : 0 ≤ V ∧ V ≤ vhi)
    (hlo : 0 < vlo) (hM : vlo ≤ M) (hL : |L| ≤ B) (hn : |n| ≤ B) :
    |a*V/M*(L-n)^2| ≤ (amax*vhi/vlo)*(2*B)^2 := by
  have hMpos : 0 < M := lt_of_lt_of_le hlo hM
  have ha' : 0 ≤ amax := ha.1.trans ha.2
  have hv' : 0 ≤ vhi := hv.1.trans hv.2
  have hb : |L-n| ≤ 2*B := by have hh := abs_sub L n; linarith
  have hs : (L-n)^2 ≤ (2*B)^2 := by
    have hh := abs_le.mp hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hh.1)]
  have hr : a*V/M ≤ amax*vhi/vlo :=
    div_le_div₀ (mul_nonneg ha' hv') (mul_le_mul ha.2 hv.2 hv.1 ha') hlo hM
  rw [abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg ha.1 hv.1) (le_of_lt hMpos)) (sq_nonneg _))]
  exact mul_le_mul hr hs (sq_nonneg _) (div_nonneg (mul_nonneg ha' hv') (le_of_lt hlo))

/-- Actual H_x source: its conditional mean n is allowed to vary with the
approximate density. The bounds on n follow from conditional_average_abs_bound. -/
theorem entropy_Hx_source_L1 (pn an Vn Mn Ln nn : ℕ → Ω → ℝ)
    (p a V M L n : Ω → ℝ) (amax vlo vhi B : ℝ)
    (hpn : ∀ i, Integrable (pn i) μ) (hp : Integrable p μ)
    (hms : ∀ i, AEStronglyMeasurable (an i) μ ∧ AEStronglyMeasurable (Vn i) μ ∧
      AEStronglyMeasurable (Mn i) μ ∧ AEStronglyMeasurable (Ln i) μ ∧ AEStronglyMeasurable (nn i) μ)
    (hml : AEStronglyMeasurable a μ ∧ AEStronglyMeasurable V μ ∧ AEStronglyMeasurable M μ ∧
      AEStronglyMeasurable L μ ∧ AEStronglyMeasurable n μ)
    (hlo : 0 < vlo) (haMax : 0 ≤ amax) (hvhi : 0 ≤ vhi)
    (hb : ∀ i, ∀ᵐ x ∂μ, (0 ≤ an i x ∧ an i x ≤ amax) ∧
      (0 ≤ Vn i x ∧ Vn i x ≤ vhi) ∧ vlo ≤ Mn i x ∧ |Ln i x| ≤ B ∧ |nn i x| ≤ B)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => an i x) atTop (𝓝 (a x)) ∧
      Tendsto (fun i => Vn i x) atTop (𝓝 (V x)) ∧ Tendsto (fun i => Mn i x) atTop (𝓝 (M x)) ∧
      Tendsto (fun i => Ln i x) atTop (𝓝 (L x)) ∧ Tendsto (fun i => nn i x) atTop (𝓝 (n x)))
    (hpt : Tendsto (fun i => ∫ x, |pn i x-p x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => (a x*V x/M x*(L x-n x)^2)*p x) μ ∧
    Tendsto (fun i => ∫ x, |(an i x*Vn i x/Mn i x*(Ln i x-nn i x)^2)*pn i x-
      (a x*V x/M x*(L x-n x)^2)*p x| ∂μ) atTop (𝓝 0) := by
  apply bounded_multiplier_L1 pn (fun i x => an i x*Vn i x/Mn i x*(Ln i x-nn i x)^2) p
    (fun x => a x*V x/M x*(L x-n x)^2) ((amax*vhi/vlo)*(2*B)^2) hpn hp
    (fun i => (ae_real_div ((hms i).1.mul (hms i).2.1) (hms i).2.2.1).mul
      (((hms i).2.2.2.1.sub (hms i).2.2.2.2).pow 2))
    (ae_real_div (hml.1.mul hml.2.1) hml.2.2.1 |>.mul ((hml.2.2.2.1.sub hml.2.2.2.2).pow 2))
    (mul_nonneg (div_nonneg (mul_nonneg haMax hvhi) (le_of_lt hlo)) (sq_nonneg _))
  · intro i
    filter_upwards [hb i] with x hx
    exact shape_coefficient_bound _ _ _ _ _ _ _ _ _ hx.1 hx.2.1 hlo hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
  · filter_upwards [ht,ae_all_iff.mpr hb] with x hx hbx
    have hm : vlo ≤ M x := ge_of_tendsto hx.2.2.1 (Eventually.of_forall (fun i => (hbx i).2.2.1))
    exact ((hx.1.mul hx.2.1).div hx.2.2.1 (ne_of_gt (lt_of_lt_of_le hlo hm))).mul
      ((hx.2.2.2.1.sub hx.2.2.2.2).pow 2)
  · exact hpt


theorem marginal_source_coefficient_bound (a c M I amin vlo vhi B : ℝ)
    (ha : 0 < amin) (haa : amin ≤ a) (hc : |c| ≤ B)
    (hv : 0 < vlo) (hM : vlo ≤ M ∧ M ≤ vhi) (hI : 0 ≤ I ∧ I ≤ 1/vlo) :
    |(c^2/a)*(M*I-1)| ≤ (B^2/amin)*(vhi/vlo+1) := by
  have ha' : 0 < a := lt_of_lt_of_le ha haa
  have hsq : c^2 ≤ B^2 := by
    have hh := abs_le.mp hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hh.1)]
  have hr : c^2/a ≤ B^2/amin := div_le_div₀ (sq_nonneg _) hsq ha haa
  have hK := conditional_K_abs_bound M I vlo vhi hv hM hI
  rw [abs_mul,abs_of_nonneg (div_nonneg (sq_nonneg _) (le_of_lt ha'))]
  exact mul_le_mul hr hK (abs_nonneg _) (div_nonneg (sq_nonneg _) (le_of_lt ha))

/-- Actual marginal source J=q (a_x+a+aS)^2 K/a. Here cn denotes
that known scalar-coefficient combination, and I the inverse variance moment.
No convergence or bound of J itself is an input. -/
theorem entropy_J_source_L1 (qn an cn Mn In : ℕ → Ω → ℝ)
    (q a c M I : Ω → ℝ) (amin vlo vhi B : ℝ)
    (hqn : ∀ i, Integrable (qn i) μ) (hq : Integrable q μ)
    (hms : ∀ i, AEStronglyMeasurable (an i) μ ∧ AEStronglyMeasurable (cn i) μ ∧
      AEStronglyMeasurable (Mn i) μ ∧ AEStronglyMeasurable (In i) μ)
    (hml : AEStronglyMeasurable a μ ∧ AEStronglyMeasurable c μ ∧
      AEStronglyMeasurable M μ ∧ AEStronglyMeasurable I μ)
    (ha : 0 < amin) (hv : 0 < vlo) (hvhi : 0 ≤ vhi)
    (hb : ∀ i, ∀ᵐ x ∂μ, amin ≤ an i x ∧ |cn i x| ≤ B ∧
      (vlo ≤ Mn i x ∧ Mn i x ≤ vhi) ∧ (0 ≤ In i x ∧ In i x ≤ 1/vlo))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => an i x) atTop (𝓝 (a x)) ∧
      Tendsto (fun i => cn i x) atTop (𝓝 (c x)) ∧ Tendsto (fun i => Mn i x) atTop (𝓝 (M x)) ∧
      Tendsto (fun i => In i x) atTop (𝓝 (I x)))
    (hqt : Tendsto (fun i => ∫ x, |qn i x-q x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => ((c x)^2/a x*(M x*I x-1))*q x) μ ∧
    Tendsto (fun i => ∫ x, |((cn i x)^2/an i x*(Mn i x*In i x-1))*qn i x-
      ((c x)^2/a x*(M x*I x-1))*q x| ∂μ) atTop (𝓝 0) := by
  apply bounded_multiplier_L1 qn (fun i x => (cn i x)^2/an i x*(Mn i x*In i x-1)) q
    (fun x => (c x)^2/a x*(M x*I x-1)) ((B^2/amin)*(vhi/vlo+1)) hqn hq
    (fun i => (ae_real_div ((hms i).2.1.pow 2) (hms i).1).mul (((hms i).2.2.1.mul (hms i).2.2.2).sub aestronglyMeasurable_const))
    ((ae_real_div (hml.2.1.pow 2) hml.1).mul ((hml.2.2.1.mul hml.2.2.2).sub aestronglyMeasurable_const))
    (mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt ha)) (by positivity))
  · intro i
    filter_upwards [hb i] with x hx
    exact marginal_source_coefficient_bound _ _ _ _ _ _ _ _ ha hx.1 hx.2.1 hv hx.2.2.1 hx.2.2.2
  · filter_upwards [ht,ae_all_iff.mpr hb] with x hx hbx
    have haa : amin ≤ a x := ge_of_tendsto hx.1 (Eventually.of_forall (fun i => (hbx i).1))
    exact ((hx.2.1.pow 2).div hx.1 (ne_of_gt (lt_of_lt_of_le ha haa))).mul
      ((hx.2.2.1.mul hx.2.2.2).sub_const 1)
  · exact hqt


/-- Convergence of the actual k and d fields from the primitive coefficients
and their specified spatial derivatives; no time derivative is introduced. -/
theorem lsv_remainders_ae_tendsto
    (rn en eyn ryn Vyn Vn bn : ℕ → Ω → ℝ) (r e ey ry Vy V b : Ω → ℝ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => rn n x) atTop (𝓝 (r x)) ∧
      Tendsto (fun n => en n x) atTop (𝓝 (e x)) ∧ Tendsto (fun n => eyn n x) atTop (𝓝 (ey x)) ∧
      Tendsto (fun n => ryn n x) atTop (𝓝 (ry x)) ∧ Tendsto (fun n => Vyn n x) atTop (𝓝 (Vy x)) ∧
      Tendsto (fun n => Vn n x) atTop (𝓝 (V x)) ∧ Tendsto (fun n => bn n x) atTop (𝓝 (b x)))
    (hpos : ∀ᵐ x ∂μ, 0 < e x ∧ 0 < V x) :
    (∀ᵐ x ∂μ, Tendsto (fun n => rn n x*eyn n x+en n x*ryn n x+
      rn n x*en n x/2*(Vyn n x/Vn n x)) atTop
      (𝓝 (r x*ey x+e x*ry x+r x*e x/2*(Vy x/V x)))) ∧
    (∀ᵐ x ∂μ, Tendsto (fun n => bn n x/en n x-eyn n x) atTop (𝓝 (b x/e x-ey x))) := by
  constructor
  · filter_upwards [ht,hpos] with x hx hp
    exact ((hx.1.mul hx.2.2.1).add (hx.2.1.mul hx.2.2.2.1)).add
      (((hx.1.mul hx.2.1).div_const 2).mul (hx.2.2.2.2.1.div hx.2.2.2.2.2.1 (ne_of_gt hp.2)))
  · filter_upwards [ht,hpos] with x hx hp
    exact (hx.2.2.2.2.2.2.div hx.2.1 (ne_of_gt hp.1)).sub hx.2.2.1

end
end LSV
