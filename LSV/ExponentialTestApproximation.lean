import LSV.ActualTimeDependentMoment
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

def exponentialPartial (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, x^k/(Nat.factorial k : ℝ)

theorem exponentialPartial_succ (N : ℕ) (x : ℝ) :
    exponentialPartial (N+1) x=exponentialPartial N x+x^N/(Nat.factorial N : ℝ) := by
  exact Finset.sum_range_succ _ _

/-- Actual derivative identity for every Taylor polynomial; shifted
indices avoid assumptions about formal derivatives of approximants. -/
theorem exponentialPartial_derivative (N : ℕ) (x : ℝ) :
    HasDerivAt (exponentialPartial (N+1)) (exponentialPartial N x) x := by
  induction N with
  | zero =>
    have he : exponentialPartial 1=(fun _ : ℝ => 1) := by
      funext z; simp [exponentialPartial]
    rw [he]
    simpa [exponentialPartial] using hasDerivAt_const x (1:ℝ)
  | succ N ih =>
    have he : exponentialPartial (N+1+1)=
        fun z => exponentialPartial (N+1) z+z^(N+1)/(Nat.factorial (N+1) : ℝ) := by
      funext z; exact exponentialPartial_succ (N+1) z
    rw [he]
    have hd := ih.add (((hasDerivAt_id x).pow (N+1)).div_const (Nat.factorial (N+1) : ℝ))
    convert hd using 1
    · rfl
    · rw [exponentialPartial_succ]
      simp only [Nat.add_sub_cancel,id_eq,mul_one,Nat.factorial_succ,Nat.cast_mul,
        Nat.cast_add,Nat.cast_one]
      have hf : (Nat.factorial N : ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hn : (N:ℝ)+1≠0 := by positivity
      field_simp

theorem exponentialPartial_hasSum (x : ℝ) :
    HasSum (fun k : ℕ => x^k/(Nat.factorial k : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Uniform convergence on every bounded real set, obtained from the
factorial majorant. This applies to lambda(t) U(y) on each fixed cylinder. -/
theorem exponentialPartial_uniform (R : ℝ) (hR : 0≤R) :
    TendstoUniformlyOn exponentialPartial Real.exp atTop {x : ℝ | |x|≤R} := by
  have hbound (k : ℕ) (x : ℝ) (hx : x∈{x : ℝ | |x|≤R}) :
      ‖x^k/(Nat.factorial k : ℝ)‖≤R^k/(Nat.factorial k : ℝ) := by
    simp only [norm_div,norm_pow,Real.norm_eq_abs,
      abs_of_nonneg (show (0:ℝ)≤(Nat.factorial k :ℝ) by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx k) (Nat.cast_nonneg _)
  have hh := tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial R) hbound
  have he : (fun x : ℝ => ∑' k : ℕ, x^k/(Nat.factorial k : ℝ))=Real.exp := by
    funext x; exact (exponentialPartial_hasSum x).tsum_eq
  rw [he] at hh
  exact hh

/-- Composition with any bounded space-time scalar field preserves
uniform convergence; no regularity of that field is needed here. -/
theorem exponentialPartial_uniform_comp {X : Type*} (f : X → ℝ) (s : Set X)
    (R : ℝ) (hR : 0≤R) (hb : ∀ x∈s, |f x|≤R) :
    TendstoUniformlyOn (fun n x => exponentialPartial n (f x))
      (fun x => Real.exp (f x)) atTop s := by
  exact ((exponentialPartial_uniform R hR).comp f).mono hb

theorem exponentialPartial_uniform_shift (R : ℝ) (hR : 0≤R) (k : ℕ) :
    TendstoUniformlyOn (fun n => exponentialPartial (n+k)) Real.exp atTop {x : ℝ | |x|≤R} := by
  intro u hu
  exact (tendsto_add_atTop_nat k).eventually (exponentialPartial_uniform R hR u hu)

/-- Uniform convergence may be multiplied by a bounded scalar field.
The bound is explicit and will come from the compact test cylinder. -/
theorem uniform_bounded_multiplier {X : Type*} (F : ℕ → X → ℝ) (f A : X → ℝ)
    (s : Set X) (C : ℝ) (hC : 0≤C) (hA : ∀ x∈s, |A x|≤C)
    (hF : TendstoUniformlyOn F f atTop s) :
    TendstoUniformlyOn (fun n x => A x*F n x) (fun x => A x*f x) atTop s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hδ : 0<ε/(C+1) := div_pos hε (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF _ hδ] with n hn
  intro x hx
  have hd := hn x hx
  rw [Real.dist_eq] at hd ⊢
  rw [← mul_sub,abs_mul]
  have hmul := mul_le_mul_of_nonneg_right (hA x hx) (abs_nonneg (f x-F n x))
  have he : (C+1)*(ε/(C+1))=ε := by field_simp
  have hh := mul_lt_mul_of_pos_left hd (show 0<C+1 by linarith)
  nlinarith [abs_nonneg (f x-F n x)]

/-- A single set of Taylor polynomials provides uniform convergence of
the value and both shifted derivative polynomials, with bounded chain-rule
coefficients. These are exactly the three spatial/time jets used below. -/
theorem exponentialPartial_uniform_jets {X : Type*} (f A B D : X → ℝ)
    (s : Set X) (R C : ℝ) (hR : 0≤R) (hC : 0≤C)
    (hf : ∀ x∈s, |f x|≤R)
    (hA : ∀ x∈s, |A x|≤C) (hB : ∀ x∈s, |B x|≤C) (hD : ∀ x∈s, |D x|≤C) :
    TendstoUniformlyOn (fun n x => exponentialPartial (n+2) (f x))
      (fun x => Real.exp (f x)) atTop s ∧
    TendstoUniformlyOn (fun n x => A x*exponentialPartial (n+1) (f x))
      (fun x => A x*Real.exp (f x)) atTop s ∧
    TendstoUniformlyOn (fun n x => B x*exponentialPartial (n+1) (f x)+D x*exponentialPartial n (f x))
      (fun x => B x*Real.exp (f x)+D x*Real.exp (f x)) atTop s := by
  have h₀ := exponentialPartial_uniform_comp f s R hR hf
  have h₁ := ((exponentialPartial_uniform_shift R hR 1).comp f).mono hf
  have h₂ := ((exponentialPartial_uniform_shift R hR 2).comp f).mono hf
  exact ⟨h₂,uniform_bounded_multiplier _ _ A s C hC hA h₁,
    (uniform_bounded_multiplier _ _ B s C hC hB h₁).add
      (uniform_bounded_multiplier _ _ D s C hC hD h₀)⟩

/-- The derivative fields used by the uniform approximation are genuine
derivatives of the same composed Taylor polynomial. -/
theorem exponentialPartial_composed_derivatives
    (N : ℕ) (f f₁ f₂ : ℝ → ℝ) (x : ℝ)
    (hf : HasDerivAt f (f₁ x) x) (hf₁ : HasDerivAt f₁ (f₂ x) x) :
    HasDerivAt (fun z => exponentialPartial (N+2) (f z))
      (f₁ x*exponentialPartial (N+1) (f x)) x ∧
    HasDerivAt (fun z => f₁ z*exponentialPartial (N+1) (f z))
      (f₂ x*exponentialPartial (N+1) (f x)+(f₁ x)^2*exponentialPartial N (f x)) x := by
  have h₁ := (exponentialPartial_derivative (N+1) (f x)).comp x hf
  have h₀ := (exponentialPartial_derivative N (f x)).comp x hf
  constructor
  · convert h₁ using 1 <;> first | rfl | ring
  · convert hf₁.mul h₀ using 1 <;> first | rfl | (simp only [Function.comp_def]; ring)

/-- Every approximant belongs to the finite separable test class already
proved for the actual law; no new temporal test class is assumed. -/
theorem exponentialPartial_separable (N : ℕ) (l U : ℝ) :
    exponentialPartial N (l*U)=
      ∑ k ∈ Finset.range N, (l^k/(Nat.factorial k : ℝ))*U^k := by
  unfold exponentialPartial
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_pow]
  ring

/-- Both spatial derivatives and the temporal derivative of the same
separable exponential approximant are derived from the primitive test
derivatives. The derivative orders match the Fokker--Planck generator. -/
theorem exponentialPartial_space_time_derivatives
    (N : ℕ) (l U U₁ U₂ : ℝ → ℝ) (t y l₁ : ℝ)
    (hl : HasDerivAt l l₁ t) (hU : HasDerivAt U (U₁ y) y)
    (hU₁ : HasDerivAt U₁ (U₂ y) y) :
    HasDerivAt (fun s => exponentialPartial (N+2) (l s*U y))
      (l₁*U y*exponentialPartial (N+1) (l t*U y)) t ∧
    HasDerivAt (fun z => exponentialPartial (N+2) (l t*U z))
      (l t*U₁ y*exponentialPartial (N+1) (l t*U y)) y ∧
    HasDerivAt (fun z => l t*U₁ z*exponentialPartial (N+1) (l t*U z))
      (l t*U₂ y*exponentialPartial (N+1) (l t*U y)+
        (l t*U₁ y)^2*exponentialPartial N (l t*U y)) y := by
  have ht := (exponentialPartial_derivative (N+1) (l t*U y)).comp t (hl.mul_const (U y))
  have hs := exponentialPartial_composed_derivatives N
    (fun z => l t*U z) (fun z => l t*U₁ z) (fun z => l t*U₂ z) y
    (hU.const_mul (l t)) (hU₁.const_mul (l t))
  refine ⟨?_,hs.1,hs.2⟩
  convert ht using 1 <;> first | rfl | ring

end
end LSV
