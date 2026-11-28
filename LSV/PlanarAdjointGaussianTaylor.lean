import LSV.PlanarAdjointGaussianMoments
import LSV.PlanarGaussianTaylorRemainder
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory ProbabilityTheory Set
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Smooth dependence of the actual real Gaussian density on a nonzero
scale and a varying mean. The `toNNReal` in its definition is eliminated
using the nonnegativity of the square, before differentiating. -/
theorem gaussianPDFReal_contDiff_mean_scale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} (m a u : E → ℝ)
    (hm : ContDiff ℝ n m) (ha : ContDiff ℝ n a) (hu : ContDiff ℝ n u)
    (ha0 : ∀ x, a x ≠ 0) :
    ContDiff ℝ n (fun x => gaussianPDFReal (m x) ((a x)^2).toNNReal (u x)) := by
  have hpos (x : E) : 0 < 2 * Real.pi * (a x)^2 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_ne_zero (ha0 x))
  have hs : ContDiff ℝ n (fun x => Real.sqrt (2*Real.pi*(a x)^2)) :=
    (contDiff_const.mul (ha.pow 2)).sqrt (fun x => (hpos x).ne')
  have he : ContDiff ℝ n (fun x => Real.exp (-((u x-m x)^2)/(2*(a x)^2))) :=
    (((hu.sub hm).pow 2).neg.div (contDiff_const.mul (ha.pow 2))
      (fun x => by have := ha0 x; positivity)).exp
  have hp := (hs.inv (fun x => (Real.sqrt_pos.mpr (hpos x)).ne')).mul he
  simpa only [gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg _), one_div, Pi.inv_apply] using hp

/-- A triangular Gaussian with spatially varying coefficients is C^n
in its source and observation variables wherever both pivots are nonzero.
This statement uses the explicit density of the actual Markov kernel. -/
theorem planarTriangularGaussianDensity_contDiff_parameters
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} (mx my a b c u v : E → ℝ)
    (hmx : ContDiff ℝ n mx) (hmy : ContDiff ℝ n my)
    (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) (hc : ContDiff ℝ n c)
    (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v)
    (ha0 : ∀ x, a x ≠ 0) (hc0 : ∀ x, c x ≠ 0) :
    ContDiff ℝ n (fun x => planarTriangularGaussianDensity
      (mx x) (my x) (a x) (b x) (c x) (u x,v x)) := by
  exact (gaussianPDFReal_contDiff_mean_scale mx a u hmx ha hu ha0).mul
    (gaussianPDFReal_contDiff_mean_scale
      (fun x => my x+b x*((u x-mx x)/a x)) c v
      (hmy.add (hb.mul ((hu.sub hmx).div ha ha0))) hc hv hc0)

theorem planarAdjointGaussianSource_contDiff
    {n : ℕ∞ω} (ρ mx my a b c : (ℝ × ℝ) → ℝ)
    (hρ : ContDiff ℝ n ρ) (hmx : ContDiff ℝ n mx) (hmy : ContDiff ℝ n my)
    (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) (hc : ContDiff ℝ n c)
    (ha0 : ∀ x, a x ≠ 0) (hc0 : ∀ x, c x ≠ 0) (z : ℝ × ℝ) :
    ContDiff ℝ n (fun x => planarAdjointGaussianSource ρ mx my a b c x z) :=
  hρ.mul (planarTriangularGaussianDensity_contDiff_parameters mx my a b c
    (fun _ => z.1) (fun _ => z.2) hmx hmy ha hb hc contDiff_const contDiff_const ha0 hc0)

theorem planarAdjointGaussianSource_hasCompactSupport
    (ρ mx my a b c : (ℝ × ℝ) → ℝ) (hρ : HasCompactSupport ρ) (z : ℝ × ℝ) :
    HasCompactSupport (fun x => planarAdjointGaussianSource ρ mx my a b c x z) :=
  hρ.mul_right

/-- Source-coordinate remainder. The means are allowed to contain the
small parameter; they stay fixed during the spatial Taylor expansion. -/
def planarAdjointSourceRemainder (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (r : ℝ) (y z : ℝ × ℝ) : ℝ :=
  F (y-r • z) z-F y z+r*(fderiv ℝ (fun x => F x z) y z)-
    r^2/2*planarSecondDifferential (fun x => F x z) y z z

/-- Exact integral Taylor formula with only C^3 regularity. No derivative
of a coefficient in time appears, and no remainder bound is assumed. -/
theorem planarAdjointSourceRemainder_eq_integral
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hF : ∀ z, ContDiff ℝ 3 (fun x => F x z)) (r : ℝ) (y z : ℝ × ℝ) :
    planarAdjointSourceRemainder F r y z =
      (∫ u in (0:ℝ)..1, (1-u)^2 *
        iteratedFDeriv ℝ 3 (fun x => F x z) (y-u • (r • z))
          (fun _ => -r • z))/2 := by
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv
    (f:=fun x => F x z) (x:=y) (y:=-r • z) (n:=2)
    (fun u _ => (hF z).contDiffAt)
  have he (u : ℝ) : y+u • (-r • z)=y-u • (r • z) := by module
  simp only [he] at ht
  norm_num [Finset.sum_range_succ, iteratedFDeriv_two_apply,
    planarSecondDifferential, smul_eq_mul] at ht
  simp only [← sub_eq_add_neg, Nat.reduceAdd] at ht
  unfold planarAdjointSourceRemainder planarSecondDifferential
  simp only [neg_smul]
  linarith

/-- Actual C^3 Gaussian source densities satisfy the exact remainder
formula; positivity/nondegeneracy is the only Gaussian-specific input. -/
theorem planarAdjointGaussianSource_taylor
    (ρ mx my a b c : (ℝ × ℝ) → ℝ)
    (hρ : ContDiff ℝ 3 ρ) (hmx : ContDiff ℝ 3 mx) (hmy : ContDiff ℝ 3 my)
    (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b) (hc : ContDiff ℝ 3 c)
    (ha0 : ∀ x, a x ≠ 0) (hc0 : ∀ x, c x ≠ 0) (r : ℝ) (y z : ℝ × ℝ) :
    planarAdjointSourceRemainder (planarAdjointGaussianSource ρ mx my a b c) r y z =
      (∫ u in (0:ℝ)..1, (1-u)^2 *
        iteratedFDeriv ℝ 3
          (fun x => planarAdjointGaussianSource ρ mx my a b c x z)
          (y-u • (r • z)) (fun _ => -r • z))/2 :=
  planarAdjointSourceRemainder_eq_integral _
    (planarAdjointGaussianSource_contDiff ρ mx my a b c hρ hmx hmy ha hb hc ha0 hc0) r y z

end
end LSV
