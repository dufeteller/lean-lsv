import LSV.PositiveKernelChaining
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- A closed interval of radius e fits into the intersection of the two
admissible spatial balls when their center distance has margin 2e. -/
theorem real_closed_radius_interval (x y A B e : ℝ)
    (hA : e<A) (hB : e<B) (he : 0≤e) (hxy : |x-y|≤A+B-2*e) :
    ∃ z₀ : ℝ,∀ z∈Icc (z₀-e) (z₀+e),|x-z|≤A ∧ |z-y|≤B := by
  let a := A-e
  let b := B-e
  let z₀ := (b*x+a*y)/(a+b)
  have ha : 0<a := sub_pos.mpr hA
  have hb : 0<b := sub_pos.mpr hB
  have hab : 0<a+b := add_pos ha hb
  have hxz : x-z₀=a/(a+b)*(x-y) := by dsimp [z₀]; field_simp; ring
  have hzy : z₀-y=b/(a+b)*(x-y) := by dsimp [z₀]; field_simp; ring
  have hd : |x-y|≤a+b := by dsimp [a,b]; linarith
  have hxa : |x-z₀|≤a := by
    rw [hxz,abs_mul,abs_of_pos (div_pos ha hab)]
    have hh := mul_le_mul_of_nonneg_left hd (div_nonneg ha.le hab.le)
    rwa [div_mul_cancel₀ a hab.ne'] at hh
  have hyb : |z₀-y|≤b := by
    rw [hzy,abs_mul,abs_of_pos (div_pos hb hab)]
    have hh := mul_le_mul_of_nonneg_left hd (div_nonneg hb.le hab.le)
    rwa [div_mul_cancel₀ b hab.ne'] at hh
  refine ⟨z₀,?_⟩
  intro z hz
  have hzz : |z₀-z|≤e := abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have hxx := abs_sub_le x z₀ z
  have hyy := abs_sub_le z z₀ y
  rw [abs_sub_comm z z₀] at hyy
  constructor <;> dsimp [a,b] at hxa hyb <;> linarith

/-- Quantitative two-block convolution, integrating over an actual interval
of length 2e. No regularity of the kernels is presumed. -/
theorem integral_mul_lower_of_closed_radii
    (f g : ℝ → ℝ) (x y A B e F G : ℝ)
    (hA : e<A) (hB : e<B) (he : 0≤e) (hF : 0≤F) (hG : 0≤G)
    (hxy : |x-y|≤A+B-2*e) (hf : ∀ z,0≤f z) (hg : ∀ z,0≤g z)
    (hfp : ∀ z,|x-z|≤A → F≤f z) (hgp : ∀ z,|z-y|≤B → G≤g z)
    (hi : Integrable (fun z=>f z*g z)) :
    F*G*(2*e)≤∫ z,f z*g z := by
  obtain ⟨z₀,hz₀⟩ := real_closed_radius_interval x y A B e hA hB he hxy
  have hvol : volume.real (Icc (z₀-e) (z₀+e))=2*e := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  calc
    _ = ∫ z in Icc (z₀-e) (z₀+e),F*G := by rw [integral_const,measureReal_restrict_apply_univ,hvol]; simp only [smul_eq_mul]; ring
    _ ≤ ∫ z in Icc (z₀-e) (z₀+e),f z*g z := by
      apply integral_mono_ae (integrable_const _) hi.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      exact mul_le_mul (hfp z (hz₀ z hz).1) (hgp z (hz₀ z hz).2) hG (hf z)
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ (fun z=>mul_nonneg (hf z) (hg z)))

/-- Quantitative transition hypotheses. The Chapman--Kolmogorov identity
and the integrability of its product remain explicit obligations. -/
structure ScalarKernelQuantitativeHypotheses
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (T δ r κ : ℝ) : Prop where
  delta_pos : 0<δ
  radius_pos : 0<r
  local_constant_pos : 0<κ
  nonneg : ∀ s t,0≤s → s<t → t≤T → ∀ x y,0≤P s t x y
  product_integrable : ∀ s u t,0≤s → s<u → u<t → t≤T → ∀ x y,
    Integrable (fun z=>P s u x z*P u t z y)
  compose : ∀ s u t,0≤s → s<u → u<t → t≤T → ∀ x y,
    P s t x y=∫ z,P s u x z*P u t z y
  near_diagonal : ∀ s t,0≤s → s<t → t≤T → t-s≤δ → ∀ x y,
    |x-y|≤r*Real.sqrt (t-s) → κ/Real.sqrt (t-s)≤P s t x y

namespace ScalarKernelQuantitativeHypotheses

/-- An (n+1)-step lower bound. Each intermediate integration contributes
an interval of length r sqrt(h)/2, preserving a uniform geometric margin. -/
theorem equal_steps {P : ℝ → ℝ → ℝ → ℝ → ℝ} {T δ r κ : ℝ}
    (d : ScalarKernelQuantitativeHypotheses P T δ r κ)
    (h : ℝ) (hh : 0<h) (hhδ : h≤δ) (n : ℕ) :
    ∀ s x y,0≤s → s+((n+1:ℕ):ℝ)*h≤T →
      |x-y|≤((n+1:ℕ):ℝ)*r*Real.sqrt h/2 →
      κ/Real.sqrt h*(κ*r/2)^n≤P s (s+((n+1:ℕ):ℝ)*h) x y := by
  have hr := d.radius_pos
  have hk := d.local_constant_pos
  have hroot := Real.sqrt_pos.mpr hh
  induction n with
  | zero =>
    intro s x y hs ht hxy
    simp only [Nat.zero_add,Nat.cast_one,one_mul,pow_zero,mul_one] at ht hxy ⊢
    have hxy' : |x-y|≤r*Real.sqrt (s+h-s) := by
      simpa only [add_sub_cancel_left] using (hxy.trans (by nlinarith [mul_pos hr hroot] : r*Real.sqrt h/2≤r*Real.sqrt h))
    simpa only [add_sub_cancel_left] using d.near_diagonal s (s+h) hs (by linarith) ht (by simpa) x y hxy'
  | succ n ih =>
    intro s x y hs ht hxy
    let u := s+((n+1:ℕ):ℝ)*h
    let t := s+((n+1+1:ℕ):ℝ)*h
    have hn : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
    have hn1 : (1:ℝ)≤((n+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hsu : s<u := by dsimp [u]; linarith [mul_pos hn hh]
    have hdiff : t-u=h := by dsimp [t,u]; push_cast; ring
    have hut : u<t := by linarith
    change t≤T at ht
    change _≤P s t x y
    rw [d.compose s u t hs hsu hut ht x y]
    have hrad : 0<r*Real.sqrt h := mul_pos hr hroot
    have hA : r*Real.sqrt h/4<((n+1:ℕ):ℝ)*r*Real.sqrt h/2 := by nlinarith
    have hB : r*Real.sqrt h/4<r*Real.sqrt h := by linarith
    have hgeom : |x-y|≤((n+1:ℕ):ℝ)*r*Real.sqrt h/2+r*Real.sqrt h-2*(r*Real.sqrt h/4) := by
      convert hxy using 1 <;> push_cast <;> ring
    have hl := integral_mul_lower_of_closed_radii
      (P s u x) (fun z=>P u t z y) x y
      (((n+1:ℕ):ℝ)*r*Real.sqrt h/2) (r*Real.sqrt h) (r*Real.sqrt h/4)
      (κ/Real.sqrt h*(κ*r/2)^n) (κ/Real.sqrt h)
      hA hB (by positivity) (by positivity) (by positivity) hgeom
      (d.nonneg s u hs hsu (hut.le.trans ht) x)
      (fun z=>d.nonneg u t (hs.trans hsu.le) hut ht z y)
      (fun z hz=>ih s x z hs (hut.le.trans ht) hz)
      (fun z hz=>by
        have hh' := d.near_diagonal u t (hs.trans hsu.le) hut ht (hdiff ▸ hhδ) z y (by simpa only [hdiff] using hz)
        simpa only [hdiff] using hh')
      (d.product_integrable s u t hs hsu hut ht x y)
    convert hl using 1
    rw [pow_succ]
    field_simp
    <;> ring

end ScalarKernelQuantitativeHypotheses
end
end LSV
