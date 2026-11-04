import LSV.GridDensitySpaceTime

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem rightHeaviside_measurable (a : ℝ) : Measurable (rightHeaviside a) := by
  exact measurable_const.piecewise measurableSet_Ioi measurable_const

theorem finiteJumpPath_measurable {N : ℕ} (initial : ℝ) (times jumps : Fin N → ℝ) :
    Measurable (finiteJumpPath initial times jumps) := by
  unfold finiteJumpPath
  apply measurable_const.add
  exact Finset.measurable_sum _ (fun i _ => (rightHeaviside_measurable (times i)).const_mul (jumps i))

def timeWindow (T t : ℝ) : ℝ := (Ioc 0 T).indicator (fun _ => 1) t

theorem timeWindow_heaviside (T : ℝ) (hT : 0 ≤ T) (t : ℝ) :
    timeWindow T t=rightHeaviside 0 t-rightHeaviside T t := by
  by_cases h0 : 0 < t
  · by_cases ht : t ≤ T
    · simp [timeWindow,rightHeaviside,h0,ht,show ¬T<t by linarith]
    · simp [timeWindow,rightHeaviside,h0,ht,show T<t by linarith]
  · have ht : ¬T<t := by linarith
    simp [timeWindow,rightHeaviside,h0,ht]

/-- Cutting off a path at 0 and T creates at most two boundary crossings.
Their exact Lebesgue lengths are h, not a uniform-in-h error. -/
theorem timeWindow_translation (T h : ℝ) (hT : 0 ≤ T) (hh : 0 ≤ h) :
    Integrable (fun t => timeWindow T (t+h)-timeWindow T t) volume ∧
    (∫ t, |timeWindow T (t+h)-timeWindow T t|) ≤ 2*h := by
  have h0 := heaviside_jump_translation_integrable 0 1 h hh
  have h1 := heaviside_jump_translation_integrable T 1 h hh
  simp only [one_mul,abs_one,mul_one] at h0 h1
  have he (t : ℝ) : timeWindow T (t+h)-timeWindow T t=
      (rightHeaviside 0 (t+h)-rightHeaviside 0 t)-
      (rightHeaviside T (t+h)-rightHeaviside T t) := by
    simp_rw [timeWindow_heaviside T hT]
    ring
  have hi : Integrable (fun t => timeWindow T (t+h)-timeWindow T t) volume := by
    simp_rw [he]
    exact h0.1.sub h1.1
  refine ⟨hi,?_⟩
  have hb := integral_mono hi.abs (h0.1.abs.add h1.1.abs) (fun t => by
    rw [he]
    simpa only [Pi.add_apply,sub_zero,zero_sub,abs_neg] using abs_sub_le
      (rightHeaviside 0 (t+h)-rightHeaviside 0 t) 0
      (rightHeaviside T (t+h)-rightHeaviside T t))
  change (∫ t, |timeWindow T (t+h)-timeWindow T t|) ≤
    (∫ t, (|rightHeaviside 0 (t+h)-rightHeaviside 0 t|+
      |rightHeaviside T (t+h)-rightHeaviside T t|)) at hb
  rw [integral_add h0.1.abs h1.1.abs,h0.2,h1.2] at hb
  linarith

def zeroTimeWindow (T : ℝ) (M : ℝ → ℝ) (t : ℝ) : ℝ := (Ioc 0 T).indicator M t

theorem zeroTimeWindow_mul (T : ℝ) (M : ℝ → ℝ) (t : ℝ) :
    zeroTimeWindow T M t=timeWindow T t*M t := by
  by_cases ht : t ∈ Ioc 0 T <;> simp [zeroTimeWindow,timeWindow,ht]

/-- Transfer from the constant-tail moments to the actual zero-extended
finite density. All boundary terms are justified and vanish with h. -/
theorem zeroTimeWindow_translation (T h K : ℝ) (hT : 0 ≤ T) (hh : 0 ≤ h)
    (hK : 0 ≤ K) (M : ℝ → ℝ) (hM : Measurable M) (hbound : ∀ t, |M t| ≤ K)
    (hDiff : Integrable (fun t => M (t+h)-M t) volume) :
    Integrable (fun t => zeroTimeWindow T M (t+h)-zeroTimeWindow T M t) volume ∧
    (∫ t, |zeroTimeWindow T M (t+h)-zeroTimeWindow T M t|) ≤
      (∫ t in Icc 0 T, |M (t+h)-M t|)+2*h*K := by
  have hWin := timeWindow_translation T h hT hh
  have hshift : Measurable (fun t => M (t+h)) := hM.comp (measurable_id.add_const h)
  have hErr : Integrable (fun t => (timeWindow T (t+h)-timeWindow T t)*M (t+h)) volume :=
    hWin.1.mul_bdd hshift.aestronglyMeasurable (ae_of_all _ (fun t => by simpa only [Real.norm_eq_abs] using hbound (t+h)))
  have hCore : Integrable (fun t => timeWindow T t*(M (t+h)-M t)) volume := by
    have he : (fun t => timeWindow T t*(M (t+h)-M t))=
        (Ioc 0 T).indicator (fun t => M (t+h)-M t) := by
      funext t
      by_cases ht : t ∈ Ioc 0 T <;> simp [timeWindow,ht]
    rw [he]
    exact hDiff.indicator measurableSet_Ioc
  have he (t : ℝ) : zeroTimeWindow T M (t+h)-zeroTimeWindow T M t=
      timeWindow T t*(M (t+h)-M t)+(timeWindow T (t+h)-timeWindow T t)*M (t+h) := by
    simp_rw [zeroTimeWindow_mul]
    ring
  have hi : Integrable (fun t => zeroTimeWindow T M (t+h)-zeroTimeWindow T M t) volume := by
    simp_rw [he]
    exact hCore.add hErr
  refine ⟨hi,?_⟩
  have htri := integral_mono hi.abs (hCore.abs.add hErr.abs) (fun t => by rw [he]; exact abs_add_le _ _)
  change (∫ t, |zeroTimeWindow T M (t+h)-zeroTimeWindow T M t|) ≤
    (∫ t, (|timeWindow T t*(M (t+h)-M t)|+
      |(timeWindow T (t+h)-timeWindow T t)*M (t+h)|)) at htri
  rw [integral_add hCore.abs hErr.abs] at htri
  have hCoreEq : (∫ t, |timeWindow T t*(M (t+h)-M t)|)=(∫ t in Icc 0 T, |M (t+h)-M t|) := by
    have hp : (fun t => |timeWindow T t*(M (t+h)-M t)|)=
        (Ioc 0 T).indicator (fun t => |M (t+h)-M t|) := by
      funext t
      by_cases ht : t ∈ Ioc 0 T <;> simp [timeWindow,ht]
    rw [hp,integral_indicator measurableSet_Ioc,integral_Icc_eq_integral_Ioc]
  have hErrBound : (∫ t, |(timeWindow T (t+h)-timeWindow T t)*M (t+h)|) ≤ 2*h*K := by
    have hb := integral_mono hErr.abs (hWin.1.abs.mul_const K) (fun t => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound (t+h)) (abs_nonneg _))
    rw [integral_mul_const] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hWin.2 hK)
  rw [hCoreEq] at htri
  linarith
end
end LSV
