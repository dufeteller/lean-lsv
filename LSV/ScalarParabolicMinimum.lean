import LSV.ScalarMinimumCalculus

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Elementary parabolic minimum principle on a periodic cylinder. All
derivatives used in the proof are supplied explicitly, including the one-sided
time derivatives at its endpoints. There is no PDE existence assumption. -/
theorem scalar_periodic_parabolic_minimum
    (T L m : ℝ) (hT : 0<T) (hL : 0<L)
    (U V W H A B : ℝ × ℝ → ℝ)
    (hc : Continuous U) (hp : ∀ t, Function.Periodic (fun x => U (t,x)) L)
    (hx : ∀ t x, HasDerivAt (fun y => U (t,y)) (V (t,x)) x)
    (hxx : ∀ t x, HasDerivAt (fun y => V (t,y)) (W (t,x)) x)
    (ht : ∀ t∈Icc 0 T, ∀ x,
      HasDerivWithinAt (fun s => U (s,x)) (H (t,x)) (Icc 0 T) t)
    (hA : ∀ t∈Icc 0 T, ∀ x, 0≤A (t,x))
    (hPDE : ∀ t∈Icc 0 T, ∀ x, A (t,x)*W (t,x)+B (t,x)*V (t,x)≤H (t,x))
    (h0 : ∀ x, m≤U (0,x)) : ∀ t∈Icc 0 T, ∀ x, m≤U (t,x) := by
  have hε (ε : ℝ) (he : 0<ε) (t : ℝ) (htm : t∈Icc 0 T) (x : ℝ) : m≤U (t,x)+ε*t := by
    by_contra hh
    have hbad : U (t,x)+ε*t<m := lt_of_not_ge hh
    let Z := fun tx : ℝ × ℝ => U tx+ε*tx.1
    have hZ : Continuous Z := hc.add (continuous_const.mul continuous_fst)
    have hpZ (s : ℝ) : Function.Periodic (fun y => Z (s,y)) L := by
      intro y
      exact congrArg (fun u : ℝ => u+ε*s) (hp s y)
    obtain ⟨z,hz,hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      (show (Icc 0 t ×ˢ Icc 0 L).Nonempty from ⟨(0,0),⟨⟨le_rfl,htm.1⟩,⟨le_rfl,hL.le⟩⟩⟩)
      hZ.continuousOn
    have hminall (s : ℝ) (hs : s∈Icc 0 t) (y : ℝ) : Z z≤Z (s,y) := by
      have hb := hmin (show (s,scalarCellRepresentative L ((y/L:ℝ):UnitAddCircle))∈Icc 0 t ×ˢ Icc 0 L from
        ⟨hs,scalarCellRepresentative_mem L hL _⟩)
      change Z z≤Z (s,scalarCellRepresentative L ((y/L:ℝ):UnitAddCircle)) at hb
      exact hb.trans_eq (scalar_periodic_representative L hL _ (hpZ s) y)
    have hzm : Z z<m := (hminall t ⟨htm.1,le_rfl⟩ x).trans_lt hbad
    have hs0 : 0<z.1 := by
      by_contra hn
      have heq : z.1=0 := le_antisymm (le_of_not_gt hn) hz.1.1
      have hb := h0 z.2
      have heZ : Z z=U (0,z.2) := by
        change U (z.1,z.2)+ε*z.1=U (0,z.2)
        rw [heq]; ring
      rw [heZ] at hzm
      linarith
    have hsT : z.1≤T := hz.1.2.trans htm.2
    have hdx (y : ℝ) : HasDerivAt (fun r => Z (z.1,r)) (V (z.1,y)) y := by
      simpa only [add_zero] using (hx z.1 y).add_const (ε*z.1)
    have hlocal : IsLocalMin (fun y => Z (z.1,y)) z.2 :=
      Eventually.of_forall (fun y => hminall z.1 hz.1 y)
    have hv : V z=0 := (hdx z.2).deriv.symm.trans hlocal.deriv_eq_zero
    have hw : 0≤W z := by
      have hb := scalar_second_derivative_nonnegative_at_minimum
        (fun y => Z (z.1,y)) z.2 (hdx z.2).continuousAt hlocal
      have hed : deriv (fun y => Z (z.1,y))=(fun y => V (z.1,y)) := funext (fun y => (hdx y).deriv)
      rwa [hed,(hxx z.1 z.2).deriv] at hb
    have hdt : HasDerivWithinAt (fun s => Z (s,z.2)) (H z+ε) (Icc 0 T) z.1 := by
      convert (ht z.1 ⟨hs0.le,hsT⟩ z.2).add
        ((hasDerivAt_id z.1).const_mul ε).hasDerivWithinAt using 1 <;> simp [Z]
      funext s
      rfl
    have hnonpos := scalar_past_minimum_derivative_nonpositive _ T z.1 (H z+ε) hs0 hsT hdt
      (fun s hs => hminall s ⟨hs.1,hs.2.trans hz.1.2⟩ z.2)
    have heq := hPDE z.1 ⟨hs0.le,hsT⟩ z.2
    have hapos := hA z.1 ⟨hs0.le,hsT⟩ z.2
    have hprod := mul_nonneg hapos hw
    change A z*W z+B z*V z≤H z at heq
    rw [hv,mul_zero,add_zero] at heq
    linarith
  intro t ht x
  apply le_of_forall_pos_le_add
  intro ε he
  have hb := hε (ε/(T+1)) (div_pos he (by linarith)) t ht x
  have hm : (ε/(T+1))*t≤ε := by
    have hdiv : ε/(T+1)*(T+1)=ε := div_mul_cancel₀ ε (by linarith)
    calc
      _ ≤ ε/(T+1)*(T+1) := mul_le_mul_of_nonneg_left
        (ht.2.trans (by linarith)) (div_pos he (show 0<T+1 by linarith)).le
      _ = ε := hdiv
  linarith

end
end LSV
