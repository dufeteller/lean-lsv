import LSV.FactorPeriodization

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

theorem bounded_positive_factor_growth (η : ℝ × ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A) : FactorSubGaussianGrowth η := by
  intro e he
  refine ⟨A,hA,?_⟩
  intro t y
  rw [abs_of_pos (hη (t,y)).1]
  exact (hη (t,y)).2.trans (le_mul_of_one_le_right hA
    (Real.one_le_exp_iff.mpr (mul_nonneg he.le (sq_nonneg y))))

theorem lsvMollify_eq_kernel_average (n : ℕ) (f : ℝ × ℝ → ℝ) (t y : ℝ) :
    lsvMollify n f (t,y)=∫ u, f (t-u.1,y-u.2) ∂coefficientKernelMeasure n := by
  simpa only [mollifiedFactorDrift,one_mul] using
    (mollifiedFactorDrift_kernel_eq n f (fun _ => 1) t y).symm

theorem positive_factor_average_integrable (n : ℕ) (η : ℝ × ℝ → ℝ)
    (hm : Measurable η) (A : ℝ) (_hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A) (t y : ℝ) :
    Integrable (fun u : ℝ × ℝ => η (t-u.1,y-u.2)) (coefficientKernelMeasure n) := by
  apply (integrable_const A).mono'
  · exact (hm.comp (by fun_prop)).aestronglyMeasurable
  · exact ae_of_all _ (fun u => by
      rw [Real.norm_eq_abs,abs_of_pos (hη _).1]
      exact (hη _).2)

theorem lsvMollify_positive_factor_bounds (n : ℕ) (η : ℝ × ℝ → ℝ)
    (hm : Measurable η) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A) (t y : ℝ) :
    0 < lsvMollify n η (t,y) ∧ lsvMollify n η (t,y) ≤ A := by
  rw [lsvMollify_eq_kernel_average]
  have hi := positive_factor_average_integrable n η hm A hA hη t y
  constructor
  · apply integral_pos_iff_support_of_nonneg (fun u => (hη _).1.le) hi |>.mpr
    have hs : Function.support (fun u : ℝ × ℝ => η (t-u.1,y-u.2))=univ := by
      ext u
      simp only [Function.mem_support,mem_univ,iff_true]
      exact ne_of_gt (hη _).1
    simp [hs]
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae hi (integrable_const A) (ae_of_all _ (fun u => (hη _).2))

/-- Local lower bounds for the original diffusion are averaged, not
replaced by a common positive constant. This preserves the inverse G0
envelopes uniformly in the smoothing scale. -/
theorem lsvMollify_positive_factor_inverse_growth (η : ℝ × ℝ → ℝ)
    (hm : Measurable η) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A)
    (hinv : FactorSubGaussianGrowth (fun z => (η z)⁻¹)) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ n t y,
      (lsvMollify n η (t,y))⁻¹ ≤ C*Real.exp (e*y^2) := by
  intro e he
  obtain ⟨C,hC,hbound⟩ := hinv (e/2) (by positivity)
  refine ⟨(C+1)*Real.exp e,by positivity,?_⟩
  intro n t y
  let B := ((C+1)*Real.exp e)*Real.exp (e*y^2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hlower : ∀ᵐ u ∂coefficientKernelMeasure n, 1/B ≤ η (t-u.1,y-u.2) := by
    filter_upwards [coefficientKernelMeasure_factor_support n] with u hu
    apply (one_div_le hB (hη _).1).mpr
    have hh := hbound (t-u.1) (y-u.2)
    rw [abs_of_pos (inv_pos.mpr (hη _).1)] at hh
    have hz2 : u.2^2 ≤ 1 := by nlinarith [sq_abs u.2,abs_nonneg u.2]
    have hsq : (y-u.2)^2 ≤ 2*y^2+2 := by nlinarith [sq_nonneg (y+u.2)]
    have hx : Real.exp ((e/2)*(y-u.2)^2) ≤ Real.exp e*Real.exp (e*y^2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsq he.le])
    have hcoef : C*Real.exp ((e/2)*(y-u.2)^2) ≤ B := by
      calc
        _ ≤ C*(Real.exp e*Real.exp (e*y^2)) := mul_le_mul_of_nonneg_left hx hC
        _ ≤ (C+1)*(Real.exp e*Real.exp (e*y^2)) := by
          apply mul_le_mul_of_nonneg_right (by linarith)
          positivity
        _ = B := by dsimp [B]; ring
    simpa only [one_div] using hh.trans hcoef
  have havg : 1/B ≤ lsvMollify n η (t,y) := by
    rw [lsvMollify_eq_kernel_average]
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae (integrable_const (1/B))
        (positive_factor_average_integrable n η hm A hA hη t y) hlower
  have hp := (lsvMollify_positive_factor_bounds n η hm A hA hη t y).1
  exact (by simpa only [one_div] using (one_div_le hp hB).mpr havg)

def factorDiffusionPerturbation (n : ℕ) (η : ℝ × ℝ → ℝ) (A : ℝ)
    (z : ℝ × ℝ) : ℝ := coefficientFactorCutoff n z.2*(lsvMollify n η z-A)

def periodicFactorDiffusion (n : ℕ) (η : ℝ × ℝ → ℝ) (A : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  A+factorPeriodization (2*driftTorusRadius n) (factorDiffusionPerturbation n η A) z

theorem factorDiffusionPerturbation_zero (n : ℕ) (η : ℝ × ℝ → ℝ) (A t y : ℝ)
    (hy : 2*((n:ℝ)+1) ≤ |y|) : factorDiffusionPerturbation n η A (t,y)=0 := by
  have hχ : coefficientFactorCutoff n y=0 := by
    apply Function.notMem_support.mp
    rw [(coefficientFactorCutoff n).support_eq]
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,coefficientFactorCutoff,not_lt] using hy
  simp only [factorDiffusionPerturbation,hχ,zero_mul]

theorem periodicFactorDiffusion_eq_on_centered (n : ℕ) (η : ℝ × ℝ → ℝ) (A t y : ℝ)
    (hy : |y| ≤ driftTorusRadius n) : periodicFactorDiffusion n η A (t,y)=
      A+coefficientFactorCutoff n y*(lsvMollify n η (t,y)-A) := by
  unfold periodicFactorDiffusion
  rw [factorPeriodization_eq_on_centered (2*driftTorusRadius n) (2*((n:ℝ)+1))
    (by have := driftTorusRadius_pos n; positivity)
    (by unfold driftTorusRadius; linarith) _ (factorDiffusionPerturbation_zero n η A)
    t y (by linarith)]
  rfl

theorem periodicFactorDiffusion_smooth (n : ℕ) (η : ℝ × ℝ → ℝ)
    (hm : Measurable η) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A) :
    ContDiff ℝ ∞ (periodicFactorDiffusion n η A) := by
  have hs : ContDiff ℝ ∞ (lsvMollify n η) :=
    (lsvKernel_compact n).contDiff_convolution_left (lsmul ℝ ℝ) (lsvKernel_smooth n)
      (factorGrowth_locallyIntegrable η hm (bounded_positive_factor_growth η A hA hη))
  have hsp : ContDiff ℝ ∞ (factorDiffusionPerturbation n η A) :=
    ((coefficientFactorCutoff n).contDiff.comp contDiff_snd).mul (hs.sub contDiff_const)
  exact contDiff_const.add (factorPeriodization_smooth _ (2*((n:ℝ)+1))
    (by have := driftTorusRadius_pos n; positivity) _ hsp (factorDiffusionPerturbation_zero n η A))

theorem periodicFactorDiffusion_periodic (n : ℕ) (η : ℝ × ℝ → ℝ) (A t : ℝ) :
    Function.Periodic (fun y => periodicFactorDiffusion n η A (t,y)) (2*driftTorusRadius n) := by
  intro y
  change A+factorPeriodization _ _ (t,y+2*driftTorusRadius n)=A+factorPeriodization _ _ (t,y)
  exact congrArg (fun x : ℝ => A+x)
    (factorPeriodization_periodic (2*driftTorusRadius n) (factorDiffusionPerturbation n η A) t y)

theorem periodicFactorDiffusion_centered_bounds (n : ℕ) (η : ℝ × ℝ → ℝ)
    (hm : Measurable η) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A) (t y : ℝ) (hy : |y| ≤ driftTorusRadius n) :
    lsvMollify n η (t,y) ≤ periodicFactorDiffusion n η A (t,y) ∧
    0 < periodicFactorDiffusion n η A (t,y) ∧ periodicFactorDiffusion n η A (t,y) ≤ A := by
  rw [periodicFactorDiffusion_eq_on_centered n η A t y hy]
  have hh := lsvMollify_positive_factor_bounds n η hm A hA hη t y
  have hc0 := (coefficientFactorCutoff n).nonneg (x:=y)
  have hc1 := (coefficientFactorCutoff n).le_one (x:=y)
  constructor
  · nlinarith
  · constructor <;> nlinarith

theorem periodicFactorDiffusion_uniform_inverse_growth (η : ℝ × ℝ → ℝ)
    (hm : Measurable η) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A)
    (hinv : FactorSubGaussianGrowth (fun z => (η z)⁻¹)) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ n t y, |y| ≤ driftTorusRadius n →
      (periodicFactorDiffusion n η A (t,y))⁻¹ ≤ C*Real.exp (e*y^2) := by
  intro e he
  obtain ⟨C,hC,hbound⟩ := lsvMollify_positive_factor_inverse_growth η hm A hA hη hinv e he
  refine ⟨C,hC,?_⟩
  intro n t y hy
  have hlow := (periodicFactorDiffusion_centered_bounds n η hm A hA hη t y hy).1
  have hp := (lsvMollify_positive_factor_bounds n η hm A hA hη t y).1
  have hi : (periodicFactorDiffusion n η A (t,y))⁻¹ ≤ (lsvMollify n η (t,y))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp hlow
  exact hi.trans (hbound n t y)

theorem periodicFactorDiffusion_global_bounds (n : ℕ) (η : ℝ × ℝ → ℝ)
    (hm : Measurable η) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A) (z : ℝ × ℝ) :
    0 < periodicFactorDiffusion n η A z ∧ periodicFactorDiffusion n η A z ≤ A := by
  obtain ⟨c,hc,_,heq⟩ := periodic_value_centered _ (driftTorusRadius_pos n)
    (fun y => periodicFactorDiffusion n η A (z.1,y))
    (periodicFactorDiffusion_periodic n η A z.1) z.2
  rw [show periodicFactorDiffusion n η A z=periodicFactorDiffusion n η A (z.1,c) from heq]
  exact (periodicFactorDiffusion_centered_bounds n η hm A hA hη z.1 c hc).2

theorem periodicFactorDiffusion_uniform_global_inverse_growth (η : ℝ × ℝ → ℝ)
    (hm : Measurable η) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A)
    (hinv : FactorSubGaussianGrowth (fun z => (η z)⁻¹)) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ n t y,
      (periodicFactorDiffusion n η A (t,y))⁻¹ ≤ C*Real.exp (e*y^2) := by
  intro e he
  obtain ⟨C,hC,hbound⟩ := periodicFactorDiffusion_uniform_inverse_growth η hm A hA hη hinv e he
  refine ⟨C,hC,?_⟩
  intro n t y
  obtain ⟨c,hc,hcy,heq⟩ := periodic_value_centered _ (driftTorusRadius_pos n)
    (fun y => periodicFactorDiffusion n η A (t,y)) (periodicFactorDiffusion_periodic n η A t) y
  rw [heq]
  apply (hbound n t c hc).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have hs : c^2 ≤ y^2 := by nlinarith [sq_abs c,sq_abs y,abs_nonneg c,abs_nonneg y]
  exact mul_le_mul_of_nonneg_left hs he.le

theorem periodicFactorDiffusion_ae_tendsto (η : ℝ × ℝ → ℝ)
    (hm : Measurable η) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A) :
    ∀ᵐ z ∂volume, Tendsto (fun n => periodicFactorDiffusion n η A z) atTop (𝓝 (η z)) := by
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun n => lsvMollify n η z) atTop (𝓝 (η z)) := by
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ:=lsvMollifierBump) (K:=2) ?_ ?_
      (factorGrowth_locallyIntegrable η hm (bounded_positive_factor_growth η A hA hη))
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall (fun n => by
        change 1/((n:ℝ)+1) ≤ 2*(1/(2*((n:ℝ)+1)))
        have hn : (n:ℝ)+1≠0 := by positivity
        field_simp
        norm_num)
  filter_upwards [hlim] with z hz
  apply hz.congr'
  have hn : ∀ᶠ n : ℕ in atTop, |z.2| ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |z.2|)
  filter_upwards [hn] with n hn
  have hy : |z.2| ≤ driftTorusRadius n := by
    unfold driftTorusRadius
    have := Nat.cast_nonneg (α:=ℝ) n
    linarith
  rw [periodicFactorDiffusion_eq_on_centered n η A z.1 z.2 hy]
  have hχ : coefficientFactorCutoff n z.2=1 := by
    apply (coefficientFactorCutoff n).one_of_mem_closedBall
    simp only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,coefficientFactorCutoff]
    linarith
  rw [hχ]
  ring

/-- Constant extension of the diffusion outside the original time interval,
as in the book. This does not assume time continuity of the original data. -/
def extendedFactorDiffusion (T A : ℝ) (η : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.1 ∈ Icc 0 T then η z else A

theorem extendedFactorDiffusion_measurable (T A : ℝ) (η : ℝ × ℝ → ℝ)
    (hm : Measurable η) : Measurable (extendedFactorDiffusion T A η) :=
  hm.piecewise (measurableSet_Icc.preimage measurable_fst) measurable_const

theorem extendedFactorDiffusion_bounds (T A : ℝ) (hA : 0 < A) (η : ℝ × ℝ → ℝ)
    (hη : ∀ t ∈ Icc 0 T, ∀ y, 0 < η (t,y) ∧ η (t,y) ≤ A) :
    ∀ z, 0 < extendedFactorDiffusion T A η z ∧ extendedFactorDiffusion T A η z ≤ A := by
  intro z
  by_cases ht : z.1 ∈ Icc 0 T
  · simpa only [extendedFactorDiffusion,ite_eq_left ht] using hη z.1 ht z.2
  · simp only [extendedFactorDiffusion,ite_eq_right ht]
    exact ⟨hA,le_rfl⟩

theorem extendedFactorDiffusion_inverse_growth (T A : ℝ) (hA : 0 < A) (η : ℝ × ℝ → ℝ)
    (hinv : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ y, |(η (t,y))⁻¹| ≤ C*Real.exp (e*y^2)) :
    FactorSubGaussianGrowth (fun z => (extendedFactorDiffusion T A η z)⁻¹) := by
  intro e he
  obtain ⟨C,hC,hbound⟩ := hinv e he
  refine ⟨C+A⁻¹,by positivity,?_⟩
  intro t y
  by_cases ht : t ∈ Icc 0 T
  · simp only [extendedFactorDiffusion,ite_eq_left ht]
    apply (hbound t ht y).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.mpr hA.le))
      (Real.exp_pos _).le
  · simp only [extendedFactorDiffusion,ite_eq_right ht,abs_of_pos (inv_pos.mpr hA)]
    calc
      A⁻¹ ≤ C+A⁻¹ := le_add_of_nonneg_left hC
      _ ≤ (C+A⁻¹)*Real.exp (e*y^2) := le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp_iff.mpr (mul_nonneg he.le (sq_nonneg y)))

def originalDiffusionApproximation (T A : ℝ) (n : ℕ) (η : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  periodicFactorDiffusion n (extendedFactorDiffusion T A η) A

/-- The coefficient values, positivity, inverse envelopes and convergence
are derived from the value assumptions of (H2). The derivative envelopes
must still be checked separately from the original weak derivative. -/
theorem originalDiffusionApproximation_properties (T A : ℝ) (hA : 0 < A)
    (η : ℝ × ℝ → ℝ) (hm : Measurable η)
    (hη : ∀ t ∈ Icc 0 T, ∀ y, 0 < η (t,y) ∧ η (t,y) ≤ A)
    (hinv : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ y, |(η (t,y))⁻¹| ≤ C*Real.exp (e*y^2)) :
    (∀ n, ContDiff ℝ ∞ (originalDiffusionApproximation T A n η)) ∧
    (∀ n t, Function.Periodic (fun y => originalDiffusionApproximation T A n η (t,y))
      (2*driftTorusRadius n)) ∧
    (∀ n z, 0 < originalDiffusionApproximation T A n η z ∧
      originalDiffusionApproximation T A n η z ≤ A) ∧
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ n t y,
      (originalDiffusionApproximation T A n η (t,y))⁻¹ ≤ C*Real.exp (e*y^2)) ∧
    (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T},
      Tendsto (fun n => originalDiffusionApproximation T A n η z) atTop (𝓝 (η z))) := by
  let η₀ := extendedFactorDiffusion T A η
  have hm₀ := extendedFactorDiffusion_measurable T A η hm
  have hb₀ := extendedFactorDiffusion_bounds T A hA η hη
  have hi₀ := extendedFactorDiffusion_inverse_growth T A hA η hinv
  refine ⟨fun n => periodicFactorDiffusion_smooth n η₀ hm₀ A hA.le hb₀,
    fun n t => periodicFactorDiffusion_periodic n η₀ A t,
    fun n z => periodicFactorDiffusion_global_bounds n η₀ hm₀ A hA.le hb₀ z,
    periodicFactorDiffusion_uniform_global_inverse_growth η₀ hm₀ A hA.le hb₀ hi₀,?_⟩
  have hset : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Icc 0 T} :=
    measurableSet_Icc.preimage measurable_fst
  filter_upwards [(periodicFactorDiffusion_ae_tendsto η₀ hm₀ A hA.le hb₀).filter_mono ae_restrict_le,
    ae_restrict_mem hset] with z hz ht
  simpa only [originalDiffusionApproximation,η₀,extendedFactorDiffusion,ite_eq_left ht] using hz

end
end LSV
