import LSV.ClassicalScalarScoreEvolution
import LSV.ScalarScoreAllMoments

open MeasureTheory Set
open scoped ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarDensity
variable {d : SmoothPeriodicScalarInput}

-- The already verified spatial energy and Riccati estimates are reused
-- with explicit classical jets. No smooth extension in time is assumed.
theorem scoreMoment_nonnegative (g : ClassicalPeriodicScalarDensity d) (n : ℕ)
    (t : ℝ) (ht : t∈Icc 0 d.T) : 0≤g.scoreMoment n t := by
  apply integral_nonneg
  intro x
  apply mul_nonneg (g.positive t ht x).le
  rw [show 2*n+2=2*(n+1) by omega,pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem scoreMoment_riccati (g : ClassicalPeriodicScalarDensity d) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 d.T, ∀ x, amin≤d.a (t,x))
    (hder : ∀ t∈Icc 0 d.T, ∀ x,
      |deriv (fun y => d.a (t,y)) x|+|deriv (deriv (fun y => d.a (t,y))) x|≤K)
    (t : ℝ) (ht : t∈Ioo 0 d.T) :
    deriv (g.scoreMoment 0) t≤-(amin/2)*(g.scoreMoment 0 t)^2+
      (K^2/amin)*(1+g.scoreMoment 0 t) := by
  rw [(g.scoreMoment_hasDerivAt 0 t ht).deriv]
  have he := scalarScore_spatial_riccati (fun x => d.a (t,x)) (fun x => (g.jet 0) (t,x))
    d.L amin K d.hL.le hm hK
    (d.smooth_a.comp (contDiff_const.prodMk contDiff_id))
    (g.smooth_space 0 t)
    (g.positive t ⟨ht.1.le,ht.2.le⟩) (d.periodic_a t) (g.periodic 0 t)
    (ha t ⟨ht.1.le,ht.2.le⟩) (hder t ⟨ht.1.le,ht.2.le⟩) (g.mass t ⟨ht.1.le,ht.2.le⟩)
  simpa only [scoreMoment,g.score_slice,
    mul_zero,zero_add] using he

theorem scoreMoment_even_energy (g : ClassicalPeriodicScalarDensity d) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 d.T, ∀ x, amin≤d.a (t,x))
    (hder : ∀ t∈Icc 0 d.T, ∀ x,
      |deriv (fun y => d.a (t,y)) x|+|deriv (deriv (fun y => d.a (t,y))) x|≤K)
    (n : ℕ) (t : ℝ) (ht : t∈Ioo 0 d.T) :
    let P : ℝ := (2*(n:ℝ)+2)*(2*(n:ℝ)+1)
    deriv (g.scoreMoment n) t≤
      -(P*amin/4)*(∫ x in Icc 0 d.L,
        (g.jet 0) (t,x)*(scalarScore (fun y => (g.jet 0) (t,y)) x)^(2*n)*
          (deriv (scalarScore (fun y => (g.jet 0) (t,y))) x)^2)+
      (P*K^2/(2*amin))*((∫ x in Icc 0 d.L,
        (g.jet 0) (t,x)*(scalarScore (fun y => (g.jet 0) (t,y)) x)^(2*n))+g.scoreMoment n t) := by
  rw [(g.scoreMoment_hasDerivAt n t ht).deriv]
  simpa only [scoreMoment,g.score_slice] using
    scalarScore_spatial_even_energy (fun x => d.a (t,x)) (fun x => (g.jet 0) (t,x))
      d.L amin K d.hL.le hm hK
      (d.smooth_a.comp (contDiff_const.prodMk contDiff_id))
      (g.smooth_space 0 t)
      (g.positive t ⟨ht.1.le,ht.2.le⟩) (d.periodic_a t) (g.periodic 0 t)
      (ha t ⟨ht.1.le,ht.2.le⟩) (hder t ⟨ht.1.le,ht.2.le⟩) n
theorem scoreMoment_continuousOn (g : ClassicalPeriodicScalarDensity d) (n : ℕ) :
    ContinuousOn (g.scoreMoment n) (Icc 0 d.T) := by
  let c := fun s : ℝ => max 0 (min d.T s)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcm (s : ℝ) : c s∈Icc 0 d.T :=
    ⟨le_max_left _ _,max_le d.hT.le (min_le_left _ _)⟩
  let F := fun z : ℝ × ℝ =>
    (g.jet 0) (c z.1,z.2)*(g.score (c z.1,z.2))^(2*n+2)
  have hmap : Continuous (fun z : ℝ × ℝ => (c z.1,z.2)) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  have hq := (g.continuous 0).comp hmap
  have hS : Continuous (fun z : ℝ × ℝ => g.score (c z.1,z.2)) :=
    ((g.continuous 1).comp hmap).div hq
      (fun z => (g.positive (c z.1) (hcm _) z.2).ne')
  have hF : Continuous F := hq.mul (hS.pow _)
  have hi : Continuous (fun t => ∫ x in Icc 0 d.L, F (t,x)) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  apply hi.continuousOn.congr
  intro t ht
  have hct : c t=t := by dsimp [c]; rw [min_eq_right ht.2,max_eq_right ht.1]
  simp only [F,hct,scoreMoment]

def evenScorePower (g : ClassicalPeriodicScalarDensity d) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x in Icc 0 d.L, (g.jet 0) (t,x)*(g.score (t,x))^(2*n)

theorem evenScorePower_zero (g : ClassicalPeriodicScalarDensity d) (t : ℝ) (ht : t∈Icc 0 d.T) :
    g.evenScorePower 0 t=1 := by
  simpa only [evenScorePower,mul_zero,pow_zero,mul_one] using g.mass t ht

theorem evenScorePower_succ (g : ClassicalPeriodicScalarDensity d) (n : ℕ) :
    g.evenScorePower (n+1)=g.scoreMoment n := by
  funext t
  simp only [evenScorePower,scoreMoment,Nat.mul_add,Nat.mul_one]

theorem evenScorePower_nonnegative (g : ClassicalPeriodicScalarDensity d) (n : ℕ)
    (t : ℝ) (ht : t∈Icc 0 d.T) : 0≤g.evenScorePower n t := by
  apply integral_nonneg
  intro x
  apply mul_nonneg (g.positive t ht x).le
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem evenScorePower_le_one_add_next (g : ClassicalPeriodicScalarDensity d) (n : ℕ)
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    g.evenScorePower n t≤1+g.evenScorePower (n+1) t := by
  have hq : ContDiff ℝ ∞ (fun x => (g.jet 0) (t,x)) := g.smooth_space 0 t
  have hs := (scalarScore_smooth _ hq (g.positive t ht)).continuous
  have hint (k : ℕ) : IntegrableOn (fun x => (g.jet 0) (t,x)*(g.score (t,x))^k)
      (Icc 0 d.L) := by
    simp_rw [g.score_slice]
    exact (hq.continuous.mul (hs.pow k)).integrableOn_Icc
  have h := integral_mono (hint (2*n))
    (hq.continuous.integrableOn_Icc.add (hint (2*(n+1))))
    (fun x => by
      have hh := mul_le_mul_of_nonneg_left
        (even_power_le_one_add_next (g.score (t,x)) n) (g.positive t ht x).le
      simpa only [Pi.add_apply,mul_add,mul_one] using! hh)
  simp only [Pi.add_apply] at h
  rw [integral_add hq.continuous.integrableOn_Icc (hint (2*(n+1))),g.mass t ht] at h
  exact h

/-- All premises of the reciprocal moment induction are derived from the
actual scalar PDE, spatial integration by parts and its mass-one identity. -/
theorem evenScorePower_riccati_from_lower (g : ClassicalPeriodicScalarDensity d) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 d.T, ∀ x, amin≤d.a (t,x))
    (hder : ∀ t∈Icc 0 d.T, ∀ x,
      |deriv (fun y => d.a (t,y)) x|+|deriv (deriv (fun y => d.a (t,y))) x|≤K)
    (n : ℕ) (B : ℝ) (hB : 0<B) (t : ℝ) (ht : t∈Ioo 0 d.T)
    (hlow : g.evenScorePower n t≤B) :
    deriv (g.evenScorePower (n+1)) t≤
      -(scalarScoreDamping amin n/B)*(g.evenScorePower (n+1) t)^2+
        scalarScoreForcing amin K n*(1+g.evenScorePower (n+1) t) := by
  let P : ℝ := (2*(n:ℝ)+2)*(2*(n:ℝ)+1)
  let S : ℝ := (2*(n:ℝ)+1)^2
  let J := ∫ x in Icc 0 d.L,
    (g.jet 0) (t,x)*(scalarScore (fun y => (g.jet 0) (t,y)) x)^(2*n)*
      (deriv (scalarScore (fun y => (g.jet 0) (t,y))) x)^2
  have hP : 0<P := by dsimp [P]; positivity
  have hS : 0<S := by dsimp [S]; positivity
  have hJ : 0≤J := by
    apply integral_nonneg
    intro x
    apply mul_nonneg
    · apply mul_nonneg (g.positive t ⟨ht.1.le,ht.2.le⟩ x).le
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    · exact sq_nonneg _
  have he := g.scoreMoment_even_energy amin K hm hK ha hder n t ht
  change deriv (g.scoreMoment n) t≤-(P*amin/4)*J+
    (P*K^2/(2*amin))*((∫ x in Icc 0 d.L,
      (g.jet 0) (t,x)*(scalarScore (fun y => (g.jet 0) (t,y)) x)^(2*n))+g.scoreMoment n t) at he
  have hco := scalarScore_even_moment_coercivity (fun x => (g.jet 0) (t,x))
    d.L d.hL.le
    (g.smooth_space 0 t)
    (g.positive t ⟨ht.1.le,ht.2.le⟩) (g.periodic 0 t) n
  have hident (k : ℕ) : (∫ x in Icc 0 d.L,
      (g.jet 0) (t,x)*(scalarScore (fun y => (g.jet 0) (t,y)) x)^(2*k))=g.evenScorePower k t := by
    simp only [evenScorePower,g.score_slice]
  have htop : (∫ x in Icc 0 d.L,
      (g.jet 0) (t,x)*(scalarScore (fun y => (g.jet 0) (t,y)) x)^(2*n+2))=g.evenScorePower (n+1) t := by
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
This interface is supplied by the constructed classical density. -/
theorem evenScorePower_uniform_interior (g : ClassicalPeriodicScalarDensity d) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 d.T, ∀ x, amin≤d.a (t,x))
    (hder : ∀ t∈Icc 0 d.T, ∀ x,
      |deriv (fun y => d.a (t,y)) x|+|deriv (deriv (fun y => d.a (t,y))) x|≤K)
    (n : ℕ) (t : ℝ) (ht : t∈Ioo 0 d.T) :
    g.evenScorePower n t≤
      scoreLadderConstant (scalarScoreDamping amin) (scalarScoreForcing amin K) n*(1+1/t)^n := by
  apply score_ladder_uniform_entry (g.evenScorePower) d.T
    (scalarScoreDamping amin) (scalarScoreForcing amin K)
    (scalarScoreDamping_positive amin hm) (scalarScoreForcing_nonnegative amin K hm)
    (fun s hs => g.evenScorePower_zero s ⟨hs.1.le,hs.2.le⟩)
    (fun k s hs => g.evenScorePower_nonnegative k s ⟨hs.1.le,hs.2.le⟩)
    (fun k s hs => by rw [g.evenScorePower_succ]; exact (g.scoreMoment_hasDerivAt k s hs).differentiableAt)
    (fun k B hB s hs hlo => g.evenScorePower_riccati_from_lower amin K hm hK ha hder k B hB s hs hlo)
    n t ht

theorem evenScorePower_uniform (g : ClassicalPeriodicScalarDensity d) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 d.T, ∀ x, amin≤d.a (t,x))
    (hder : ∀ t∈Icc 0 d.T, ∀ x,
      |deriv (fun y => d.a (t,y)) x|+|deriv (deriv (fun y => d.a (t,y))) x|≤K)
    (n : ℕ) (t : ℝ) (ht : t∈Ioc 0 d.T) :
    g.evenScorePower n t≤
      scoreLadderConstant (scalarScoreDamping amin) (scalarScoreForcing amin K) n*(1+1/t)^n := by
  cases n with
  | zero => simp [g.evenScorePower_zero t ⟨ht.1.le,ht.2⟩,scoreLadderConstant]
  | succ k =>
    apply ContinuousWithinAt.closure_le (s := Ioo 0 d.T)
      (by rw [closure_Ioo d.hT.ne]; exact ⟨ht.1.le,ht.2⟩)
    · rw [g.evenScorePower_succ]
      exact ((g.scoreMoment_continuousOn k) t ⟨ht.1.le,ht.2⟩).mono Ioo_subset_Icc_self
    · exact (continuousAt_const.mul
        ((continuousAt_const.add (continuousAt_const.div continuousAt_id ht.1.ne')).pow _)).continuousWithinAt
    · intro s hs
      exact g.evenScorePower_uniform_interior amin K hm hK ha hder (k+1) s hs

/-- Book-form rate C_n(1+t^(-n)), including t=T, for every even exponent 2n. -/
theorem evenScorePower_book_rate (g : ClassicalPeriodicScalarDensity d) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 d.T, ∀ x, amin≤d.a (t,x))
    (hder : ∀ t∈Icc 0 d.T, ∀ x,
      |deriv (fun y => d.a (t,y)) x|+|deriv (deriv (fun y => d.a (t,y))) x|≤K)
    (n : ℕ) (t : ℝ) (ht : t∈Ioc 0 d.T) :
    g.evenScorePower n t≤
      (scoreLadderConstant (scalarScoreDamping amin) (scalarScoreForcing amin K) n*2^(n-1))*(1+1/t^n) := by
  have h := g.evenScorePower_uniform amin K hm hK ha hder n t ht
  have hp := add_pow_le (show (0:ℝ)≤1 by norm_num) (one_div_pos.mpr ht.1).le n
  simp only [one_pow,div_pow] at hp
  have hmul := mul_le_mul_of_nonneg_left hp
    (scoreLadderConstant_positive (scalarScoreDamping amin) (scalarScoreForcing amin K) (scalarScoreDamping_positive amin hm) n).le
  exact h.trans (hmul.trans_eq (by ring))
theorem score_real_moment_le_even (g : ClassicalPeriodicScalarDensity d)
    (p : ℝ) (hp : 0<p) (n : ℕ) (hn : p<2*(n:ℝ))
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    (∫ x in Icc 0 d.L, (g.jet 0) (t,x)*|g.score (t,x)|^p)≤
      (g.evenScorePower n t)^(p/(2*(n:ℝ))) := by
  let A := 2*(n:ℝ)/p
  let B := A/(A-1)
  have hA : 1<A := (lt_div_iff₀ hp).mpr (by simpa using hn)
  have hAB : A.HolderConjugate B := .conjExponent hA
  have hq : ContDiff ℝ ∞ (fun x => (g.jet 0) (t,x)) :=
    g.smooth_space 0 t
  have hs : Continuous (fun x => g.score (t,x)) := by
    simp_rw [g.score_slice]
    exact (scalarScore_smooth _ hq (g.positive t ht)).continuous
  have hf := hs.abs.rpow_const (fun _ => Or.inr hp.le)
  have hexp : p*A=(2*n:ℕ) := by dsimp [A]; push_cast; field_simp
  have he (x : ℝ) : (|g.score (t,x)|^p)^A=
      (g.score (t,x))^(2*n) := by
    rw [← Real.rpow_mul (abs_nonneg _),hexp,Real.rpow_natCast,← abs_pow]
    exact abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  have hif : IntegrableOn (fun x => (g.jet 0) (t,x)*(|g.score (t,x)|^p)^A)
      (Icc 0 d.L) := by
    simp_rw [he]
    exact (hq.continuous.mul (hs.pow _)).integrableOn_Icc
  have hh := (weighted_holder_integral_bound (μ := volume.restrict (Icc 0 d.L))
    (fun x => (g.jet 0) (t,x)) (fun x => |g.score (t,x)|^p) (fun _ => 1)
    A B hAB hq.continuous.measurable hf.measurable measurable_const
    (ae_of_all _ (fun x => (g.positive t ht x).le))
    (ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg _) _))
    (ae_of_all _ (fun _ => by norm_num)) hif
    (by simpa using! hq.continuous.integrableOn_Icc)).2
  simp only [Real.one_rpow,mul_one,he] at hh
  rw [g.mass t ht,Real.one_rpow,mul_one] at hh
  have hi : 1/A=p/(2*(n:ℝ)) := by dsimp [A]; field_simp
  simpa only [hi,evenScorePower] using hh

/-- Every positive real order has the exact t^(-p/2) score rate. The constant
is explicit and independent of the period, the initial density, and T. -/
theorem score_all_moments_uniform (g : ClassicalPeriodicScalarDensity d) (amin K p : ℝ)
    (hm : 0<amin) (hK : 0≤K) (hp : 0<p)
    (ha : ∀ t∈Icc 0 d.T, ∀ x, amin≤d.a (t,x))
    (hder : ∀ t∈Icc 0 d.T, ∀ x,
      |deriv (fun y => d.a (t,y)) x|+|deriv (deriv (fun y => d.a (t,y))) x|≤K)
    (n : ℕ) (hn : p<2*(n:ℝ)) (t : ℝ) (ht : t∈Ioc 0 d.T) :
    (∫ x in Icc 0 d.L, (g.jet 0) (t,x)*|g.score (t,x)|^p)≤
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
    ∃ C : ℝ, 0<C ∧ ∀ d : SmoothPeriodicScalarInput, ∀ g : ClassicalPeriodicScalarDensity d,
      (∀ t∈Icc 0 d.T, ∀ x, amin≤d.a (t,x)) →
      (∀ t∈Icc 0 d.T, ∀ x,
        |deriv (fun y => d.a (t,y)) x|+|deriv (deriv (fun y => d.a (t,y))) x|≤K) →
      ∀ t∈Ioc 0 d.T,
      (∫ x in Icc 0 d.L, (g.jet 0) (t,x)*|g.score (t,x)|^p)≤
        C*(1+(1/t)^(p/2)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (p/2)
  have hn' : p<2*(n:ℝ) := by linarith
  let A := scoreLadderConstant (scalarScoreDamping amin) (scalarScoreForcing amin K) n
  have hA : 0<A := scoreLadderConstant_positive _ _ (scalarScoreDamping_positive amin hm) n
  refine ⟨A^(p/(2*(n:ℝ)))*(2:ℝ)^(p/2),mul_pos (Real.rpow_pos_of_pos hA _)
    (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  intro d g ha hder t ht
  exact g.score_all_moments_uniform amin K p hm hK hp ha hder n hn' t ht

end ClassicalPeriodicScalarDensity
end
end LSV
