import LSV.ScalarScoreUniformSecondMoment
import LSV.ScoreMomentLadder

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarScoreDamping (amin : ℝ) (n : ℕ) : ℝ :=
  ((2*(n:ℝ)+2)*(2*(n:ℝ)+1))*amin/(4*(2*(n:ℝ)+1)^2)

def scalarScoreForcing (amin K : ℝ) (n : ℕ) : ℝ :=
  ((2*(n:ℝ)+2)*(2*(n:ℝ)+1))*K^2/amin

theorem scalarScoreDamping_positive (amin : ℝ) (hm : 0<amin) (n : ℕ) :
    0<scalarScoreDamping amin n := by unfold scalarScoreDamping; positivity

theorem scalarScoreForcing_nonnegative (amin K : ℝ) (hm : 0<amin) (n : ℕ) :
    0≤scalarScoreForcing amin K n := by unfold scalarScoreForcing; positivity

theorem even_power_le_one_add_next (s : ℝ) (n : ℕ) : s^(2*n)≤1+s^(2*(n+1)) := by
  rw [pow_mul,pow_mul]
  by_cases h : s^2≤1
  · have hh := pow_le_one₀ (sq_nonneg s) h (n := n)
    have hn := pow_nonneg (sq_nonneg s) (n+1)
    linarith
  · have hh := pow_le_pow_right₀ (le_of_not_ge h) (Nat.le_succ n)
    simp only [Nat.succ_eq_add_one] at hh
    linarith

namespace SmoothPeriodicScalarCurve

/-- Include the zeroth moment so that the moment induction starts at mass
one, rather than at an assumed bound for an initial Fisher information. -/
def evenScorePower (g : SmoothPeriodicScalarCurve) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x in Icc 0 g.initial.Lx, g.q (t,x)*(scalarTimeScore g.q (t,x))^(2*n)

theorem evenScorePower_zero (g : SmoothPeriodicScalarCurve) (t : ℝ) (ht : t∈Icc 0 g.T) :
    g.evenScorePower 0 t=1 := by
  simpa only [evenScorePower,mul_zero,pow_zero,mul_one] using g.mass_q t ht

theorem evenScorePower_succ (g : SmoothPeriodicScalarCurve) (n : ℕ) :
    g.evenScorePower (n+1)=g.scoreMoment n := by
  funext t
  simp only [evenScorePower,scoreMoment,scalarEvenScoreMoment,Nat.mul_add,Nat.mul_one]

theorem evenScorePower_nonnegative (g : SmoothPeriodicScalarCurve) (n : ℕ)
    (t : ℝ) (ht : t∈Icc 0 g.T) : 0≤g.evenScorePower n t := by
  apply integral_nonneg
  intro x
  apply mul_nonneg (g.positive_q t ht x).le
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem evenScorePower_le_one_add_next (g : SmoothPeriodicScalarCurve) (n : ℕ)
    (t : ℝ) (ht : t∈Icc 0 g.T) :
    g.evenScorePower n t≤1+g.evenScorePower (n+1) t := by
  have hq : ContDiff ℝ ∞ (fun x => g.q (t,x)) := g.smooth_q.comp (contDiff_const.prodMk contDiff_id)
  have hs := (scalarScore_smooth _ hq (g.positive_q t ht)).continuous
  have hint (k : ℕ) : IntegrableOn (fun x => g.q (t,x)*(scalarTimeScore g.q (t,x))^k)
      (Icc 0 g.initial.Lx) := by
    simp_rw [scalarTimeScore_slice g.q g.smooth_q]
    exact (hq.continuous.mul (hs.pow k)).integrableOn_Icc
  have h := integral_mono (hint (2*n))
    (hq.continuous.integrableOn_Icc.add (hint (2*(n+1))))
    (fun x => by
      have hh := mul_le_mul_of_nonneg_left
        (even_power_le_one_add_next (scalarTimeScore g.q (t,x)) n) (g.positive_q t ht x).le
      simpa only [Pi.add_apply,mul_add,mul_one] using! hh)
  simp only [Pi.add_apply] at h
  rw [integral_add hq.continuous.integrableOn_Icc (hint (2*(n+1))),g.mass_q t ht] at h
  exact h

/-- All premises of the reciprocal moment induction are derived from the
actual scalar PDE, spatial integration by parts and its mass-one identity. -/
theorem evenScorePower_riccati_from_lower (g : SmoothPeriodicScalarCurve) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 g.T, ∀ x, amin≤g.a (t,x))
    (hder : ∀ t∈Icc 0 g.T, ∀ x,
      |deriv (fun y => g.a (t,y)) x|+|deriv (deriv (fun y => g.a (t,y))) x|≤K)
    (n : ℕ) (B : ℝ) (hB : 0<B) (t : ℝ) (ht : t∈Ioo 0 g.T)
    (hlow : g.evenScorePower n t≤B) :
    deriv (g.evenScorePower (n+1)) t≤
      -(scalarScoreDamping amin n/B)*(g.evenScorePower (n+1) t)^2+
        scalarScoreForcing amin K n*(1+g.evenScorePower (n+1) t) := by
  let P : ℝ := (2*(n:ℝ)+2)*(2*(n:ℝ)+1)
  let S : ℝ := (2*(n:ℝ)+1)^2
  let J := ∫ x in Icc 0 g.initial.Lx,
    g.q (t,x)*(scalarScore (fun y => g.q (t,y)) x)^(2*n)*
      (deriv (scalarScore (fun y => g.q (t,y))) x)^2
  have hP : 0<P := by dsimp [P]; positivity
  have hS : 0<S := by dsimp [S]; positivity
  have hJ : 0≤J := by
    apply integral_nonneg
    intro x
    apply mul_nonneg
    · apply mul_nonneg (g.positive_q t ⟨ht.1.le,ht.2.le⟩ x).le
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    · exact sq_nonneg _
  have he := g.scoreMoment_even_energy amin K hm hK ha hder n t ht
  change deriv (g.scoreMoment n) t≤-(P*amin/4)*J+
    (P*K^2/(2*amin))*((∫ x in Icc 0 g.initial.Lx,
      g.q (t,x)*(scalarScore (fun y => g.q (t,y)) x)^(2*n))+g.scoreMoment n t) at he
  have hco := scalarScore_even_moment_coercivity (fun x => g.q (t,x))
    g.initial.Lx g.initial.hLx.le
    (g.smooth_q.comp (contDiff_const.prodMk contDiff_id))
    (g.positive_q t ⟨ht.1.le,ht.2.le⟩) (g.periodic_q t) n
  have hident (k : ℕ) : (∫ x in Icc 0 g.initial.Lx,
      g.q (t,x)*(scalarScore (fun y => g.q (t,y)) x)^(2*k))=g.evenScorePower k t := by
    simp only [evenScorePower,scalarTimeScore_slice g.q g.smooth_q]
  have htop : (∫ x in Icc 0 g.initial.Lx,
      g.q (t,x)*(scalarScore (fun y => g.q (t,y)) x)^(2*n+2))=g.evenScorePower (n+1) t := by
    simpa only [Nat.mul_add,Nat.mul_one] using hident (n+1)
  rw [htop,hident n] at hco
  change (g.evenScorePower (n+1) t)^2≤S*J*g.evenScorePower n t at hco
  have hjB := hco.trans (mul_le_mul_of_nonneg_left hlow (mul_nonneg hS.le hJ))
  have hfrac : (g.evenScorePower (n+1) t)^2/(S*B)≤J :=
    (div_le_iff₀ (mul_pos hS hB)).mpr (by nlinarith [hjB])
  have hAJ := mul_le_mul_of_nonneg_left hfrac (show 0≤P*amin/4 by positivity)
  have heq : (P*amin/4)*((g.evenScorePower (n+1) t)^2/(S*B))=
      (scalarScoreDamping amin n/B)*(g.evenScorePower (n+1) t)^2 := by
    change (P*amin/4)*((g.evenScorePower (n+1) t)^2/(S*B))=
      (P*amin/(4*S)/B)*(g.evenScorePower (n+1) t)^2
    field_simp
    <;> ring
  rw [heq] at hAJ
  rw [hident n,← g.evenScorePower_succ n] at he
  have hlo := g.evenScorePower_le_one_add_next n t ⟨ht.1.le,ht.2.le⟩
  have hhi := g.evenScorePower_nonnegative (n+1) t ⟨ht.1.le,ht.2.le⟩
  have hcoef : 0≤P*K^2/(2*amin) := by positivity
  have hsource := mul_le_mul_of_nonneg_left hlo hcoef
  have htwice : scalarScoreForcing amin K n=2*(P*K^2/(2*amin)) := by
    dsimp [scalarScoreForcing,P]; ring
  rw [htwice]
  nlinarith

/-- All even score moments with universal constants, at interior times.
The q curve is still an input; its estimates are conclusions. -/
theorem evenScorePower_uniform_interior (g : SmoothPeriodicScalarCurve) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 g.T, ∀ x, amin≤g.a (t,x))
    (hder : ∀ t∈Icc 0 g.T, ∀ x,
      |deriv (fun y => g.a (t,y)) x|+|deriv (deriv (fun y => g.a (t,y))) x|≤K)
    (n : ℕ) (t : ℝ) (ht : t∈Ioo 0 g.T) :
    g.evenScorePower n t≤
      scoreLadderConstant (scalarScoreDamping amin) (scalarScoreForcing amin K) n*(1+1/t)^n := by
  apply score_ladder_uniform_entry (g.evenScorePower) g.T
    (scalarScoreDamping amin) (scalarScoreForcing amin K)
    (scalarScoreDamping_positive amin hm) (scalarScoreForcing_nonnegative amin K hm)
    (fun s hs => g.evenScorePower_zero s ⟨hs.1.le,hs.2.le⟩)
    (fun k s hs => g.evenScorePower_nonnegative k s ⟨hs.1.le,hs.2.le⟩)
    (fun k s hs => by rw [g.evenScorePower_succ]; exact (g.scoreMoment_hasDerivAt k s hs).differentiableAt)
    (fun k B hB s hs hlo => g.evenScorePower_riccati_from_lower amin K hm hK ha hder k B hB s hs hlo)
    n t ht

theorem evenScorePower_uniform (g : SmoothPeriodicScalarCurve) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 g.T, ∀ x, amin≤g.a (t,x))
    (hder : ∀ t∈Icc 0 g.T, ∀ x,
      |deriv (fun y => g.a (t,y)) x|+|deriv (deriv (fun y => g.a (t,y))) x|≤K)
    (n : ℕ) (t : ℝ) (ht : t∈Ioc 0 g.T) :
    g.evenScorePower n t≤
      scoreLadderConstant (scalarScoreDamping amin) (scalarScoreForcing amin K) n*(1+1/t)^n := by
  cases n with
  | zero => simp [g.evenScorePower_zero t ⟨ht.1.le,ht.2⟩,scoreLadderConstant]
  | succ k =>
    apply ContinuousWithinAt.closure_le (s := Ioo 0 g.T)
      (by rw [closure_Ioo g.positive_T.ne]; exact ⟨ht.1.le,ht.2⟩)
    · rw [g.evenScorePower_succ]
      exact ((g.scoreMoment_continuousOn k) t ⟨ht.1.le,ht.2⟩).mono Ioo_subset_Icc_self
    · exact (continuousAt_const.mul
        ((continuousAt_const.add (continuousAt_const.div continuousAt_id ht.1.ne')).pow _)).continuousWithinAt
    · intro s hs
      exact g.evenScorePower_uniform_interior amin K hm hK ha hder (k+1) s hs

/-- Book-form rate C_n(1+t^(-n)), including t=T, for every even exponent 2n. -/
theorem evenScorePower_book_rate (g : SmoothPeriodicScalarCurve) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 g.T, ∀ x, amin≤g.a (t,x))
    (hder : ∀ t∈Icc 0 g.T, ∀ x,
      |deriv (fun y => g.a (t,y)) x|+|deriv (deriv (fun y => g.a (t,y))) x|≤K)
    (n : ℕ) (t : ℝ) (ht : t∈Ioc 0 g.T) :
    g.evenScorePower n t≤
      (scoreLadderConstant (scalarScoreDamping amin) (scalarScoreForcing amin K) n*2^(n-1))*(1+1/t^n) := by
  have h := g.evenScorePower_uniform amin K hm hK ha hder n t ht
  have hp := add_pow_le (show (0:ℝ)≤1 by norm_num) (one_div_pos.mpr ht.1).le n
  simp only [one_pow,div_pow] at hp
  have hmul := mul_le_mul_of_nonneg_left hp
    (scoreLadderConstant_positive (scalarScoreDamping amin) (scalarScoreForcing amin K) (scalarScoreDamping_positive amin hm) n).le
  exact h.trans (hmul.trans_eq (by ring))

end SmoothPeriodicScalarCurve
end
end LSV
