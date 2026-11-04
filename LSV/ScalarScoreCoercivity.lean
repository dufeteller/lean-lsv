import LSV.TorusData

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The actual spatial logarithmic score of a positive scalar density. -/
def scalarScore (q : ℝ → ℝ) (x : ℝ) : ℝ := deriv q x/q x

theorem scalarScore_smooth (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hp : ∀ x, 0 < q x) : ContDiff ℝ ∞ (scalarScore q) :=
  ((contDiff_infty_iff_deriv.mp hq).2).div hq (fun x => (hp x).ne')

theorem scalarScore_periodic (q : ℝ → ℝ) (L : ℝ) (hq : ContDiff ℝ ∞ q)
    (hper : Function.Periodic q L) : Function.Periodic (scalarScore q) L := by
  have hd := derivative_periodic q (deriv q) L hper
    (fun x => (hq.differentiable (by simp) x).hasDerivAt)
  intro x
  dsimp [scalarScore]
  rw [hper x,hd x]

theorem scalarScore_density_identity (q : ℝ → ℝ) (hp : ∀ x, 0 < q x) (x : ℝ) :
    q x*scalarScore q x=deriv q x := by
  dsimp [scalarScore]
  field_simp [(hp x).ne']

/-- Periodic integration by parts for every even score moment, including
p=2. No scalar PDE, lower bound on the density, or estimate on its score is
assumed. In particular the constant does not depend on the torus length. -/
theorem scalarScore_even_moment_identity (q : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hq : ContDiff ℝ ∞ q) (hp : ∀ x, 0 < q x) (hper : Function.Periodic q L) (n : ℕ) :
    (∫ x in Icc 0 L, q x*(scalarScore q x)^(2*n+2))=
      -(2*(n:ℝ)+1)*(∫ x in Icc 0 L,
        q x*(scalarScore q x)^(2*n)*deriv (scalarScore q) x) := by
  let S := scalarScore q
  have hs := scalarScore_smooth q hq hp
  have hsp := scalarScore_periodic q L hq hper
  have h := periodic_integration_by_parts (fun x => S x^(2*n+1))
    (fun x => (2*(n:ℝ)+1)*S x^(2*n)*deriv S x) q (deriv q) L 0
    (fun x => by change (scalarScore q (x+L))^_=_; rw [hsp x]) hper
    (fun x => by
      convert ((hs.differentiable (by simp) x).hasDerivAt.pow (2*n+1)) using 1 <;> simp [S])
    (fun x => (hq.differentiable (by simp) x).hasDerivAt)
    (by exact (continuous_const.mul (hs.continuous.pow _)).mul ((contDiff_infty_iff_deriv.mp hs).2).continuous)
    ((contDiff_infty_iff_deriv.mp hq).2).continuous
  simp only [zero_add,intervalIntegral.integral_of_le hL,← integral_Icc_eq_integral_Ioc] at h
  have he1 : (fun x => S x^(2*n+1)*deriv q x)=(fun x => q x*S x^(2*n+2)) := by
    funext x
    rw [← scalarScore_density_identity q hp x]
    change S x^(2*n+1)*(q x*S x)=q x*S x^(2*n+2)
    rw [show 2*n+2=(2*n+1)+1 by omega,pow_succ]
    ring
  have he2 : (fun x => ((2*(n:ℝ)+1)*S x^(2*n)*deriv S x)*q x)=
      (fun x => (2*(n:ℝ)+1)*(q x*S x^(2*n)*deriv S x)) := by funext x; ring
  rw [he1,he2,integral_const_mul] at h
  simpa only [neg_mul] using h

/-- The even-score coercive estimate before moment interpolation. Both
weighted Cauchy--Schwarz and the preceding integration by parts are proved
for the same density. This is uniform in the period and initial density. -/
theorem scalarScore_even_moment_coercivity (q : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hq : ContDiff ℝ ∞ q) (hp : ∀ x, 0 < q x) (hper : Function.Periodic q L) (n : ℕ) :
    (∫ x in Icc 0 L, q x*(scalarScore q x)^(2*n+2))^2 ≤
      (2*(n:ℝ)+1)^2 *
      (∫ x in Icc 0 L, q x*(scalarScore q x)^(2*n)*(deriv (scalarScore q) x)^2) *
      (∫ x in Icc 0 L, q x*(scalarScore q x)^(2*n)) := by
  let S := scalarScore q
  have hs := (scalarScore_smooth q hq hp).continuous
  have hd := ((contDiff_infty_iff_deriv.mp (scalarScore_smooth q hq hp)).2).continuous
  have hcs := weighted_cauchy_schwarz (μ := volume.restrict (Icc 0 L)) q
    (fun x => S x^n*deriv S x) (fun x => S x^n) (ae_of_all _ (fun x => (hp x).le))
    ((hq.continuous.mul (((hs.pow n).mul hd).pow 2)).integrableOn_Icc)
    (((hq.continuous.mul ((hs.pow n).mul hd)).mul (hs.pow n)).integrableOn_Icc)
    ((hq.continuous.mul ((hs.pow n).pow 2)).integrableOn_Icc)
  have hp2 (x : ℝ) : (S x^n)^2=S x^(2*n) := by rw [← pow_mul]; congr 1; omega
  have hmid : (fun x => q x*(S x^n*deriv S x)*(S x^n))=
      (fun x => q x*S x^(2*n)*deriv S x) := by
    funext x
    rw [← hp2 x]
    ring
  have hleft : (fun x => q x*(S x^n*deriv S x)^2)=
      (fun x => q x*S x^(2*n)*(deriv S x)^2) := by
    funext x
    rw [mul_pow,hp2 x,mul_assoc]
  simp_rw [hmid,hleft,hp2] at hcs
  rw [scalarScore_even_moment_identity q L hL hq hp hper n, mul_pow, neg_sq]
  exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg (2*(n:ℝ)+1))).trans_eq (by ring)

/-- Mass one closes the p=2 coercivity: I₂² ≤ J₂, with constant exactly one. -/
theorem scalarScore_fisher_coercivity (q : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hq : ContDiff ℝ ∞ q) (hp : ∀ x, 0 < q x) (hper : Function.Periodic q L)
    (hm : (∫ x in Icc 0 L, q x)=1) :
    (∫ x in Icc 0 L, q x*(scalarScore q x)^2)^2 ≤
      (∫ x in Icc 0 L, q x*(deriv (scalarScore q) x)^2) := by
  simpa only [mul_zero,zero_add,Nat.cast_zero,pow_zero,mul_one,one_pow,one_mul,hm]
    using scalarScore_even_moment_coercivity q L hL hq hp hper 0

end
end LSV
