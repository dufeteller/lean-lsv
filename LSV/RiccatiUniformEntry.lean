import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Reciprocal comparison on an arbitrary positive-time interval. No bound
on the starting value is used. The constants depend only on c and C. -/
theorem riccati_interval_entry (I : ℝ → ℝ) (a b c C : ℝ)
    (hab : a<b) (hc : 0<c) (hC : 0≤C)
    (hI : ∀ s∈Icc a b, DifferentiableAt ℝ I s)
    (hpos : ∀ s∈Icc a b, 0≤I s)
    (he : ∀ s∈Ioo a b, deriv I s≤-c*(I s)^2+C*(1+I s)) :
    I b≤Real.exp ((2*c*(1+C/c)+C)*(b-a))/(c*(b-a)) := by
  let B := 1+C/c
  let K := 2*c*B+C
  have hB : 1≤B := by dsimp [B]; linarith [div_nonneg hC hc.le]
  have hB0 : 0<B := lt_of_lt_of_le zero_lt_one hB
  have hcB : c*B=c+C := by dsimp [B]; field_simp
  have hconst : C≤c*B^2+C*B := by
    have h1 : B≤B^2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    nlinarith [mul_nonneg hC hB0.le]
  let F := fun s => Real.exp (K*(s-a))/(I s+B)
  have hden (s : ℝ) (hs : s∈Icc a b) : 0<I s+B := by linarith [hpos s hs]
  have hd (s : ℝ) (hs : s∈Icc a b) :
      HasDerivAt F
        (Real.exp (K*(s-a))*(K*(I s+B)-deriv I s)/(I s+B)^2) s := by
    have h := ((((hasDerivAt_id s).sub_const a).const_mul K).exp).div
      ((hI s hs).hasDerivAt.add_const B) (hden s hs).ne'
    convert! h using 1 <;> dsimp [F] <;> ring
  have hder (s : ℝ) (hs : s∈Ioo a b) : c≤deriv F s := by
    have hscc : s∈Icc a b := ⟨hs.1.le,hs.2.le⟩
    have hnum : c*(I s+B)^2≤K*(I s+B)-deriv I s := by
      have hi := he s hs
      dsimp [K]
      nlinarith
    have hsq : 0<(I s+B)^2 := sq_pos_of_pos (hden s hscc)
    have hratio : c≤(K*(I s+B)-deriv I s)/(I s+B)^2 :=
      (le_div_iff₀ hsq).mpr hnum
    have hK : 0≤K := by dsimp [K]; positivity
    have hexp : 1≤Real.exp (K*(s-a)) := Real.one_le_exp (mul_nonneg hK (sub_nonneg.mpr hs.1.le))
    rw [(hd s hscc).deriv,mul_div_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hratio (Real.exp_pos (K*(s-a))).le]
  have hle := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => hder s (by simpa only [interior_Icc] using hs))
    a (show a∈Icc a b from ⟨le_rfl,hab.le⟩)
    b (show b∈Icc a b from ⟨hab.le,le_rfl⟩) hab.le
  have hFa : 0<F a := div_pos (Real.exp_pos _) (hden a ⟨le_rfl,hab.le⟩)
  have hFb : c*(b-a)≤Real.exp (K*(b-a))/(I b+B) := by
    change c*(b-a)≤F b
    linarith
  have hprod := (le_div_iff₀ (hden b ⟨hab.le,le_rfl⟩)).mp hFb
  have hcb : 0<c*(b-a) := mul_pos hc (sub_pos.mpr hab)
  have hupper : I b+B≤Real.exp (K*(b-a))/(c*(b-a)) :=
    (le_div_iff₀ hcb).mpr (by nlinarith [hprod])
  change I b≤Real.exp (K*(b-a))/(c*(b-a))
  linarith

/-- Global-in-horizon reciprocal entry bound for a nonnegative Riccati
subsolution, independent of its initial value. Only interior times occur. -/
theorem riccati_uniform_entry (I : ℝ → ℝ) (T c C : ℝ)
    (hc : 0<c) (hC : 0≤C)
    (hI : ∀ s∈Ioo 0 T, DifferentiableAt ℝ I s)
    (hpos : ∀ s∈Ioo 0 T, 0≤I s)
    (he : ∀ s∈Ioo 0 T, deriv I s≤-c*(I s)^2+C*(1+I s))
    (t : ℝ) (ht : t∈Ioo 0 T) :
    I t≤(2*Real.exp (2*c*(1+C/c)+C)/c)*(1+1/t) := by
  let d := min (t/2) 1
  have hd : 0<d := lt_min (by linarith [ht.1]) zero_lt_one
  have hdt : d≤t/2 := min_le_left _ _
  have hd1 : d≤1 := min_le_right _ _
  have ha : 0<t-d := by linarith [ht.1]
  have hab : t-d<t := by linarith
  have hsub (s : ℝ) (hs : s∈Icc (t-d) t) : s∈Ioo 0 T :=
    ⟨ha.trans_le hs.1,hs.2.trans_lt ht.2⟩
  have h := riccati_interval_entry I (t-d) t c C hab hc hC
    (fun s hs => hI s (hsub s hs)) (fun s hs => hpos s (hsub s hs))
    (fun s hs => he s (hsub s ⟨hs.1.le,hs.2.le⟩))
  rw [show t-(t-d)=d by ring] at h
  let K := 2*c*(1+C/c)+C
  have hK : 0≤K := by dsimp [K]; positivity
  have hexp : Real.exp (K*d)≤Real.exp K :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h1 : I t≤Real.exp K/(c*d) :=
    h.trans (div_le_div_of_nonneg_right hexp (mul_pos hc hd).le)
  have hinv : 1/d≤2*(1+1/t) := by
    apply (div_le_iff₀ hd).mpr
    dsimp [d]
    by_cases hh : t/2≤1
    · rw [min_eq_left hh]
      have hn := ht.1.ne'
      field_simp
      nlinarith [ht.1]
    · rw [min_eq_right (le_of_not_ge hh)]
      have htinv : 0<1/t := one_div_pos.mpr ht.1
      linarith
  have h2 := mul_le_mul_of_nonneg_left hinv (div_nonneg (Real.exp_pos K).le hc.le)
  calc
    I t≤Real.exp K/(c*d) := h1
    _≤(2*Real.exp K/c)*(1+1/t) := by
      convert h2 using 1 <;> field_simp <;> ring

end
end LSV
