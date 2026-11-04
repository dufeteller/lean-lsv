import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- Two open one-dimensional balls overlap whenever their center distance
is smaller than the sum of their positive radii. -/
theorem real_open_radius_overlap (x y A B : ℝ) (hA : 0<A) (hB : 0<B)
    (hxy : |x-y|<A+B) :
    {z : ℝ | |x-z|<A ∧ |z-y|<B}.Nonempty := by
  let z := (B*x+A*y)/(A+B)
  have hAB : 0<A+B := add_pos hA hB
  have hxz : x-z=A/(A+B)*(x-y) := by dsimp [z]; field_simp; ring
  have hzy : z-y=B/(A+B)*(x-y) := by dsimp [z]; field_simp; ring
  refine ⟨z,?_,?_⟩
  · rw [hxz,abs_mul,abs_of_pos (div_pos hA hAB)]
    have hh := mul_lt_mul_of_pos_left hxy (div_pos hA hAB)
    have he : A/(A+B)*(A+B)=A := div_mul_cancel₀ A hAB.ne'
    rwa [he] at hh
  · rw [hzy,abs_mul,abs_of_pos (div_pos hB hAB)]
    have hh := mul_lt_mul_of_pos_left hxy (div_pos hB hAB)
    have he : B/(A+B)*(A+B)=B := div_mul_cancel₀ B hAB.ne'
    rwa [he] at hh

/-- Positive overlap propagates through an actual integrable convolution.
Continuity of the functions themselves is unnecessary: only the geometric
open set on which both are positive is used. -/
theorem integral_mul_pos_of_open_radii
    (f g : ℝ → ℝ) (x y A B : ℝ) (hA : 0<A) (hB : 0<B)
    (hxy : |x-y|<A+B) (hf : ∀ z,0≤f z) (hg : ∀ z,0≤g z)
    (hfp : ∀ z,|x-z|<A → 0<f z) (hgp : ∀ z,|z-y|<B → 0<g z)
    (hi : Integrable (fun z=>f z*g z)) :
    0<∫ z,f z*g z := by
  let U := {z : ℝ | |x-z|<A ∧ |z-y|<B}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const.sub continuous_id).abs continuous_const).inter
      (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const)
  have hpos : 0<volume U := hU.measure_pos volume (real_open_radius_overlap x y A B hA hB hxy)
  apply (integral_pos_iff_support_of_nonneg (fun z=>mul_nonneg (hf z) (hg z)) hi).mpr
  apply hpos.trans_le (measure_mono ?_)
  intro z hz
  exact ne_of_gt (mul_pos (hfp z hz.1) (hgp z hz.2))

/-- The hypotheses are deliberately explicit. In particular Chapman--
Kolmogorov is a real integral identity AND its product is integrable;
these properties still have to be verified for a constructed kernel. -/
structure ScalarKernelChainingHypotheses
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (T δ r : ℝ) : Prop where
  delta_pos : 0<δ
  radius_pos : 0<r
  nonneg : ∀ s t,0≤s → s<t → t≤T → ∀ x y,0≤P s t x y
  product_integrable : ∀ s u t,0≤s → s<u → u<t → t≤T → ∀ x y,
    Integrable (fun z=>P s u x z*P u t z y)
  compose : ∀ s u t,0≤s → s<u → u<t → t≤T → ∀ x y,
    P s t x y=∫ z,P s u x z*P u t z y
  near_diagonal : ∀ s t,0≤s → s<t → t≤T → t-s≤δ → ∀ x y,
    |x-y|<r*Real.sqrt (t-s) → 0<P s t x y

namespace ScalarKernelChainingHypotheses

/-- The two-block step uses positivity on open geometric neighborhoods. -/
theorem two_blocks {P : ℝ → ℝ → ℝ → ℝ → ℝ} {T δ r : ℝ}
    (d : ScalarKernelChainingHypotheses P T δ r)
    (s u t x y A B : ℝ) (hs : 0≤s) (hsu : s<u) (hut : u<t) (ht : t≤T)
    (hA : 0<A) (hB : 0<B) (hxy : |x-y|<A+B)
    (hleft : ∀ z,|x-z|<A → 0<P s u x z)
    (hright : ∀ z,|z-y|<B → 0<P u t z y) : 0<P s t x y := by
  rw [d.compose s u t hs hsu hut ht x y]
  exact integral_mul_pos_of_open_radii _ _ x y A B hA hB hxy
    (d.nonneg s u hs hsu (hut.le.trans ht) x)
    (fun z=>d.nonneg u t (hs.trans hsu.le) hut ht z y)
    hleft hright (d.product_integrable s u t hs hsu hut ht x y)

/-- Induction for n+1 equal time steps. The admissible spatial distance
is the sum of their near-diagonal radii. -/
theorem equal_steps {P : ℝ → ℝ → ℝ → ℝ → ℝ} {T δ r : ℝ}
    (d : ScalarKernelChainingHypotheses P T δ r)
    (h : ℝ) (hh : 0<h) (hhδ : h≤δ) (n : ℕ) :
    ∀ s x y,0≤s → s+((n+1:ℕ):ℝ)*h≤T →
      |x-y|<((n+1:ℕ):ℝ)*r*Real.sqrt h →
      0<P s (s+((n+1:ℕ):ℝ)*h) x y := by
  induction n with
  | zero =>
    intro s x y hs ht hxy
    simp only [Nat.zero_add,Nat.cast_one,one_mul] at ht hxy ⊢
    exact d.near_diagonal s (s+h) hs (by linarith) ht (by simpa) x y (by simpa using hxy)
  | succ n ih =>
    intro s x y hs ht hxy
    let u := s+((n+1:ℕ):ℝ)*h
    let t := s+((n+1+1:ℕ):ℝ)*h
    have hn : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
    have hsu : s<u := by dsimp [u]; linarith [mul_pos hn hh]
    have hdiff : t-u=h := by dsimp [t,u]; push_cast; ring
    have hut : u<t := by linarith
    change t≤T at ht
    change 0<P s t x y
    apply d.two_blocks s u t x y (((n+1:ℕ):ℝ)*r*Real.sqrt h) (r*Real.sqrt h)
      hs hsu hut ht (by have := d.radius_pos; positivity) (by have := d.radius_pos; positivity)
    · convert hxy using 1 <;> push_cast <;> ring
    · intro z hz
      exact ih s x z hs (hut.le.trans ht) hz
    · intro z hz
      apply d.near_diagonal u t (hs.trans hsu.le) hut ht (hdiff ▸ hhδ) z y
      simpa only [hdiff] using hz

/-- Strict positivity at every spatial pair follows from finitely many
local steps. This does not assert that a particular parametrix already
satisfies the preceding hypotheses. -/
theorem positive {P : ℝ → ℝ → ℝ → ℝ → ℝ} {T δ r : ℝ}
    (d : ScalarKernelChainingHypotheses P T δ r)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) : 0<P s t x y := by
  let τ := t-s
  have hτ : 0<τ := sub_pos.mpr hst
  obtain ⟨n,hn⟩ := exists_nat_gt (max (τ/δ) (|x-y|^2/(r^2*τ)))
  let N : ℝ := ((n+1:ℕ):ℝ)
  have hN : 0<N := by dsimp [N]; positivity
  have hNn : (n:ℝ)<N := by dsimp [N]; push_cast; linarith
  have hnδ : τ/δ<N := (le_max_left _ _).trans_lt (hn.trans hNn)
  have hnxy : |x-y|^2/(r^2*τ)<N := (le_max_right _ _).trans_lt (hn.trans hNn)
  let h := τ/N
  have hh : 0<h := div_pos hτ hN
  have hhδ : h≤δ := by
    have hprod := (div_lt_iff₀ d.delta_pos).mp hnδ
    exact ((div_le_iff₀ hN).mpr (by nlinarith)).trans le_rfl
  have hend : s+N*h=t := by dsimp [h,τ]; rw [mul_div_cancel₀ _ hN.ne']; ring
  have hrpos := d.radius_pos
  have hrad : 0≤N*r*Real.sqrt h := by positivity
  have hsq : (N*r*Real.sqrt h)^2=N*r^2*τ := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hh.le]
    dsimp [h]
    field_simp
  have hdist : |x-y|<N*r*Real.sqrt h := by
    apply (sq_lt_sq₀ (abs_nonneg _) hrad).mp
    rw [hsq]
    have hprod := (div_lt_iff₀ (by positivity : 0<r^2*τ)).mp hnxy
    nlinarith
  have hp := d.equal_steps h hh hhδ n s x y hs (by change s+N*h≤T; rwa [hend]) hdist
  change 0<P s (s+N*h) x y at hp
  rwa [hend] at hp

end ScalarKernelChainingHypotheses
end
end LSV
