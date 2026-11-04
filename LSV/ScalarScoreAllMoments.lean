import LSV.ScalarScoreUniformEvenMoments
import LSV.WeightedHolderBudgets

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A real-power version of the elementary two-term bound, including exponents
below one. No convexity assumption on the exponent is needed. -/
theorem one_add_rpow_le (u p : ℝ) (hu : 0≤u) (hp : 0≤p) :
    (1+u)^p≤(2:ℝ)^p*(1+u^p) := by
  by_cases h : u≤1
  · have hh := Real.rpow_le_rpow (by positivity : (0:ℝ)≤1+u) (by linarith : 1+u≤2) hp
    have hu' := Real.rpow_nonneg hu p
    have h2 := Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) p
    nlinarith
  · have hh := Real.rpow_le_rpow (by positivity : (0:ℝ)≤1+u) (by linarith : 1+u≤2*u) hp
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hu] at hh
    have h2 := Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) p
    linarith

namespace SmoothPeriodicScalarCurve

/-- Interpolation uses the actual probability density, rather than the length
of the period. Thus it introduces no dependence on the size of the torus. -/
theorem score_real_moment_le_even (g : SmoothPeriodicScalarCurve)
    (p : ℝ) (hp : 0<p) (n : ℕ) (hn : p<2*(n:ℝ))
    (t : ℝ) (ht : t∈Icc 0 g.T) :
    (∫ x in Icc 0 g.initial.Lx, g.q (t,x)*|scalarTimeScore g.q (t,x)|^p)≤
      (g.evenScorePower n t)^(p/(2*(n:ℝ))) := by
  let A := 2*(n:ℝ)/p
  let B := A/(A-1)
  have hA : 1<A := (lt_div_iff₀ hp).mpr (by simpa using hn)
  have hAB : A.HolderConjugate B := .conjExponent hA
  have hq : ContDiff ℝ ∞ (fun x => g.q (t,x)) :=
    g.smooth_q.comp (contDiff_const.prodMk contDiff_id)
  have hs : Continuous (fun x => scalarTimeScore g.q (t,x)) := by
    simp_rw [scalarTimeScore_slice g.q g.smooth_q]
    exact (scalarScore_smooth _ hq (g.positive_q t ht)).continuous
  have hf := hs.abs.rpow_const (fun _ => Or.inr hp.le)
  have hexp : p*A=(2*n:ℕ) := by dsimp [A]; push_cast; field_simp
  have he (x : ℝ) : (|scalarTimeScore g.q (t,x)|^p)^A=
      (scalarTimeScore g.q (t,x))^(2*n) := by
    rw [← Real.rpow_mul (abs_nonneg _),hexp,Real.rpow_natCast,← abs_pow]
    exact abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  have hif : IntegrableOn (fun x => g.q (t,x)*(|scalarTimeScore g.q (t,x)|^p)^A)
      (Icc 0 g.initial.Lx) := by
    simp_rw [he]
    exact (hq.continuous.mul (hs.pow _)).integrableOn_Icc
  have hh := (weighted_holder_integral_bound (μ := volume.restrict (Icc 0 g.initial.Lx))
    (fun x => g.q (t,x)) (fun x => |scalarTimeScore g.q (t,x)|^p) (fun _ => 1)
    A B hAB hq.continuous.measurable hf.measurable measurable_const
    (ae_of_all _ (fun x => (g.positive_q t ht x).le))
    (ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg _) _))
    (ae_of_all _ (fun _ => by norm_num)) hif
    (by simpa using! hq.continuous.integrableOn_Icc)).2
  simp only [Real.one_rpow,mul_one,he] at hh
  rw [g.mass_q t ht,Real.one_rpow,mul_one] at hh
  have hi : 1/A=p/(2*(n:ℝ)) := by dsimp [A]; field_simp
  simpa only [hi,evenScorePower] using hh

/-- Every positive real order has the exact t^(-p/2) score rate. The constant
is explicit and independent of the period, the initial density, and T. -/
theorem score_all_moments_uniform (g : SmoothPeriodicScalarCurve) (amin K p : ℝ)
    (hm : 0<amin) (hK : 0≤K) (hp : 0<p)
    (ha : ∀ t∈Icc 0 g.T, ∀ x, amin≤g.a (t,x))
    (hder : ∀ t∈Icc 0 g.T, ∀ x,
      |deriv (fun y => g.a (t,y)) x|+|deriv (deriv (fun y => g.a (t,y))) x|≤K)
    (n : ℕ) (hn : p<2*(n:ℝ)) (t : ℝ) (ht : t∈Ioc 0 g.T) :
    (∫ x in Icc 0 g.initial.Lx, g.q (t,x)*|scalarTimeScore g.q (t,x)|^p)≤
      ((scoreLadderConstant (scalarScoreDamping amin) (scalarScoreForcing amin K) n)^
        (p/(2*(n:ℝ)))*(2:ℝ)^(p/2))*(1+(1/t)^(p/2)) := by
  let C := scoreLadderConstant (scalarScoreDamping amin) (scalarScoreForcing amin K) n
  have hC : 0<C := scoreLadderConstant_positive _ _ (scalarScoreDamping_positive amin hm) n
  have hn0 : (n:ℝ)≠0 := by linarith
  have hpn : 0≤p/(2*(n:ℝ)) := by apply div_nonneg hp.le; linarith
  have hpow := Real.rpow_le_rpow (g.evenScorePower_nonnegative n t ⟨ht.1.le,ht.2⟩)
    (g.evenScorePower_uniform amin K hm hK ha hder n t ht) hpn
  have ht0 : 0<t := ht.1
  have hprod : (C*(1+1/t)^n)^(p/(2*(n:ℝ)))=
      C^(p/(2*(n:ℝ)))*(1+1/t)^(p/2) := by
    rw [Real.mul_rpow hC.le (by positivity)]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : (0:ℝ)≤1+1/t)]
    congr 2
    field_simp
  change (g.evenScorePower n t)^(p/(2*(n:ℝ)))≤(C*(1+1/t)^n)^(p/(2*(n:ℝ))) at hpow
  rw [hprod] at hpow
  have hsum := one_add_rpow_le (1/t) (p/2) (by positivity) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hC.le (p/(2*(n:ℝ))))
  exact (g.score_real_moment_le_even p hp n hn t ⟨ht.1.le,ht.2⟩).trans
    (hpow.trans (hmul.trans_eq (by ring)))

/-- The constant is chosen BEFORE the scalar curve. This is the uniform
score budget for any family with the same primitive coefficient bounds. -/
theorem scalar_score_uniform_constant (amin K p : ℝ)
    (hm : 0<amin) (hK : 0≤K) (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ g : SmoothPeriodicScalarCurve,
      (∀ t∈Icc 0 g.T, ∀ x, amin≤g.a (t,x)) →
      (∀ t∈Icc 0 g.T, ∀ x,
        |deriv (fun y => g.a (t,y)) x|+|deriv (deriv (fun y => g.a (t,y))) x|≤K) →
      ∀ t∈Ioc 0 g.T,
      (∫ x in Icc 0 g.initial.Lx, g.q (t,x)*|scalarTimeScore g.q (t,x)|^p)≤
        C*(1+(1/t)^(p/2)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (p/2)
  have hn' : p<2*(n:ℝ) := by linarith
  let A := scoreLadderConstant (scalarScoreDamping amin) (scalarScoreForcing amin K) n
  have hA : 0<A := scoreLadderConstant_positive _ _ (scalarScoreDamping_positive amin hm) n
  refine ⟨A^(p/(2*(n:ℝ)))*(2:ℝ)^(p/2),mul_pos (Real.rpow_pos_of_pos hA _)
    (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  intro g ha hder t ht
  exact g.score_all_moments_uniform amin K p hm hK hp ha hder n hn' t ht

end SmoothPeriodicScalarCurve
end
end LSV
