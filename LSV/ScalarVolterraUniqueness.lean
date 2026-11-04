import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Set
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A local Volterra contraction needs only boundedness, not continuity,
positivity of a signed solution, or a differential equation. The kernel and
the product integrals are explicit analytic premises of this auxiliary lemma. -/
theorem volterra_zero_on_short_interval
    (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (a b θ : ℝ) (hab : a≤b)
    (hθ : θ<1) (hn : ∀ t∈Icc a b,0≤f t)
    (hbounded : BddAbove (f '' Icc a b))
    (hK0 : ∀ t∈Icc a b,∀ s∈Icc a t,0≤K t s)
    (hKi : ∀ t∈Icc a b,IntervalIntegrable (K t) volume a t)
    (hfi : ∀ t∈Icc a b,IntervalIntegrable (fun s=>K t s*f s) volume a t)
    (hsmall : ∀ t∈Icc a b,(∫ s in a..t,K t s)≤θ)
    (hineq : ∀ t∈Icc a b,f t≤∫ s in a..t,K t s*f s) :
    ∀ t∈Icc a b,f t=0 := by
  let S := sSup (f '' Icc a b)
  have hne : (f '' Icc a b).Nonempty := ⟨f a,⟨a,⟨le_rfl,hab⟩,rfl⟩⟩
  have hle (t) (ht : t∈Icc a b) : f t≤S := le_csSup hbounded ⟨t,ht,rfl⟩
  have hS : 0≤S := (hn a ⟨le_rfl,hab⟩).trans (hle a ⟨le_rfl,hab⟩)
  have hcontract : S≤S*θ := by
    apply csSup_le hne
    rintro _ ⟨t,ht,rfl⟩
    calc
      f t ≤ ∫ s in a..t,K t s*f s := hineq t ht
      _ ≤ ∫ s in a..t,K t s*S := intervalIntegral.integral_mono_on ht.1
        (hfi t ht) ((hKi t ht).mul_const S) (fun s hs=>
          mul_le_mul_of_nonneg_left (hle s ⟨hs.1,hs.2.trans ht.2⟩) (hK0 t ht s hs))
      _ = S*(∫ s in a..t,K t s) := by rw [intervalIntegral.integral_mul_const]; ring
      _ ≤ S*θ := mul_le_mul_of_nonneg_left (hsmall t ht) hS
  have hSzero : S=0 := by nlinarith
  intro t ht
  exact le_antisymm (hSzero ▸ hle t ht) (hn t ht)

/-- A weakly singular Volterra inequality vanishes globally if its kernel
has uniformly small mass on sufficiently short terminal intervals. This is
the signed-uniqueness step used AFTER a Duhamel identity has been proved. -/
theorem volterra_zero_of_short_interval_mass
    (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (T h θ : ℝ)
    (hT : 0≤T) (hh : 0<h) (hθ : θ<1)
    (hn : ∀ t∈Icc 0 T,0≤f t) (hbounded : BddAbove (f '' Icc 0 T))
    (hK0 : ∀ t∈Icc 0 T,∀ s∈Icc 0 t,0≤K t s)
    (hKi : ∀ t∈Icc 0 T,IntervalIntegrable (K t) volume 0 t)
    (hfi : ∀ t∈Icc 0 T,IntervalIntegrable (fun s=>K t s*f s) volume 0 t)
    (hsmall : ∀ a t,0≤a → a≤t → t≤T → t-a≤h → (∫ s in a..t,K t s)≤θ)
    (hineq : ∀ t∈Icc 0 T,f t≤∫ s in 0..t,K t s*f s) :
    ∀ t∈Icc 0 T,f t=0 := by
  have hz : f 0=0 := le_antisymm (by simpa using hineq 0 ⟨le_rfl,hT⟩) (hn 0 ⟨le_rfl,hT⟩)
  have hstep (n : ℕ) : ∀ t∈Icc 0 (min ((n:ℝ)*h) T),f t=0 := by
    induction n with
    | zero => simpa [hT] using (show ∀ t∈Icc (0:ℝ) 0,f t=0 by simpa using hz)
    | succ n ih =>
      let a := min ((n:ℝ)*h) T
      let b := min (((n+1:ℕ):ℝ)*h) T
      have ha : 0≤a := le_min (by positivity) hT
      have hb : b≤T := min_le_right _ _
      have hab : a≤b := min_le_min (by push_cast; nlinarith) le_rfl
      have hba : b-a≤h := by
        dsimp [a,b]
        by_cases hnT : (n:ℝ)*h≤T
        · rw [min_eq_left hnT]
          have hh' := min_le_left (((n+1:ℕ):ℝ)*h) T
          push_cast at hh' ⊢
          nlinarith
        · rw [min_eq_right (le_of_not_ge hnT)]
          exact (sub_nonpos.mpr (min_le_right _ _)).trans hh.le
      have hloc := volterra_zero_on_short_interval f K a b θ hab hθ
        (fun t ht=>hn t ⟨ha.trans ht.1,ht.2.trans hb⟩)
        (hbounded.mono (image_mono (Icc_subset_Icc ha hb)))
        (fun t ht s hs=>hK0 t ⟨ha.trans ht.1,ht.2.trans hb⟩ s ⟨ha.trans hs.1,hs.2⟩)
        (fun t ht=>((IntervalIntegrable.trans_iff (by simpa [uIcc_of_le (ha.trans ht.1)] using
          (show a∈Icc 0 t from ⟨ha,ht.1⟩))).mp (hKi t ⟨ha.trans ht.1,ht.2.trans hb⟩)).2)
        (fun t ht=>((IntervalIntegrable.trans_iff (by simpa [uIcc_of_le (ha.trans ht.1)] using
          (show a∈Icc 0 t from ⟨ha,ht.1⟩))).mp (hfi t ⟨ha.trans ht.1,ht.2.trans hb⟩)).2)
        (fun t ht=>hsmall a t ha ht.1 (ht.2.trans hb) (by linarith [ht.2])) (by
          intro t ht
          have hi := (IntervalIntegrable.trans_iff (by simpa [uIcc_of_le (ha.trans ht.1)] using
            (show a∈Icc 0 t from ⟨ha,ht.1⟩))).mp (hfi t ⟨ha.trans ht.1,ht.2.trans hb⟩)
          have hzero : (∫ s in 0..a,K t s*f s)=0 := by
            calc
              _ = ∫ s in 0..a,(0:ℝ) := intervalIntegral.integral_congr (fun s hs=>by
                have hs' : s∈Icc 0 a := by simpa only [uIcc_of_le ha] using hs
                rw [ih s hs',mul_zero])
              _ = 0 := by simp
          have hh' := hineq t ⟨ha.trans ht.1,ht.2.trans hb⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals hi.1 hi.2,hzero,zero_add] at hh'
          exact hh')
      intro t ht
      by_cases hta : t≤a
      · exact ih t ⟨ht.1,hta⟩
      · exact hloc t ⟨(le_of_not_ge hta),ht.2⟩
  obtain ⟨n,hnT⟩ := exists_nat_gt (T/h)
  have hcover : T≤(n:ℝ)*h := (div_lt_iff₀ hh).mp hnT |>.le
  simpa only [min_eq_right hcover] using hstep n

/-- The integrable endpoint singularity in the one-dimensional parametrix. -/
theorem half_power_kernel_interval_integral (a t : ℝ) :
    (∫ s in a..t,(t-s)^(-(1/2:ℝ)))=2*Real.sqrt (t-a) := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ=>s^(-(1/2:ℝ))) t]
  simp only [sub_self]
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(1/2:ℝ)))]
  norm_num
  rw [Real.sqrt_eq_rpow]
  ring

/-- The corresponding slice is genuinely integrable at its diagonal. -/
theorem half_power_kernel_intervalIntegrable (a t : ℝ) :
    IntervalIntegrable (fun s=>(t-s)^(-(1/2:ℝ))) volume a t := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a:=t-a) (b:=0)
    (by norm_num : (-1:ℝ)< -(1/2:ℝ))).comp_sub_left t
  simpa only [sub_sub_cancel,sub_zero] using hi

/-- Fractional Gronwall with zero forcing for a bounded measurable function.
This does not require continuity, a sign for a kernel series, or a positive
initial density. In applications f is a norm of the signed Duhamel residual. -/
theorem volterra_half_power_zero
    (f : ℝ → ℝ) (T C : ℝ) (hT : 0≤T) (hC : 0≤C) (hf : Measurable f)
    (hn : ∀ t∈Icc 0 T,0≤f t) (hbounded : BddAbove (f '' Icc 0 T))
    (hineq : ∀ t∈Icc 0 T,f t≤∫ s in 0..t,C*(t-s)^(-(1/2:ℝ))*f s) :
    ∀ t∈Icc 0 T,f t=0 := by
  let K := fun t s : ℝ=>C*(t-s)^(-(1/2:ℝ))
  let δ := 1/(4*(C+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδid : 4*(C+1)*δ=1 := by dsimp [δ]; field_simp
  have hK0 (t) (ht : t∈Icc 0 T) (s) (hs : s∈Icc 0 t) : 0≤K t s :=
    mul_nonneg hC (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  have hKi (t) : IntervalIntegrable (K t) volume 0 t :=
    (half_power_kernel_intervalIntegrable 0 t).const_mul C
  have hfi (t) (ht : t∈Icc 0 T) :
      IntervalIntegrable (fun s=>K t s*f s) volume 0 t := by
    obtain ⟨M,hM⟩ := hbounded
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    apply ((hKi t).1.mul_const M).mono'
      ((hKi t).1.aestronglyMeasurable.mul hf.aestronglyMeasurable.restrict)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsT : s∈Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
    change ‖K t s*f s‖≤K t s*M
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hK0 t ht s ⟨hs.1.le,hs.2⟩) (hn s hsT))]
    exact mul_le_mul_of_nonneg_left (hM ⟨s,hsT,rfl⟩) (hK0 t ht s ⟨hs.1.le,hs.2⟩)
  apply volterra_zero_of_short_interval_mass f K T (δ^2) (1/2) hT (sq_pos_of_pos hδ)
    (by norm_num) hn hbounded hK0 (fun t _=>hKi t) hfi ?_ hineq
  intro a t ha hat ht hshort
  change (∫ s in a..t,C*(t-s)^(-(1/2:ℝ)))≤1/2
  rw [intervalIntegral.integral_const_mul,half_power_kernel_interval_integral]
  have hsqrt : Real.sqrt (t-a)≤δ := by
    have hh := Real.sqrt_le_sqrt hshort
    simpa only [Real.sqrt_sq_eq_abs,abs_of_pos hδ] using hh
  have hbound : C*(2*Real.sqrt (t-a))≤C*(2*δ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hC
  nlinarith

end
end LSV
