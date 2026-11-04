import LSV.ClassicalScalarNonlinearGrid

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarCurve

/-- Fixed-torus ellipticity of all the exact averaged coefficients. The
constants are derived, and are independent of the nonlinear discretization. -/
theorem grid_price_uniform_ellipticity (g : ClassicalPeriodicScalarCurve) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ N (hN : 0<N) (i : Fin N) x,
      c≤(g.averagedCoeff N hN i).a x ∧ (g.averagedCoeff N hN i).a x≤C := by
  obtain ⟨aLo,aHi,haLo,haHi,hab⟩ := positive_periodic_cylinder_bounds g.input.T g.input.L g.input.hL
    g.input.a g.input.smooth_a.continuous (fun t _ x => g.input.positive_a (t,x)) g.input.periodic_a
  obtain ⟨qLo,qHi,hqLo,hqHi,hqb⟩ := positive_periodic_cylinder_bounds g.input.T g.input.L g.input.hL
    (g.density.jet 0) (g.density.continuous 0) g.density.positive (g.density.periodic 0)
  refine ⟨aLo*qLo/qHi,aHi*qHi/qLo,by positivity,by positivity,?_⟩
  intro N hN i x
  apply averagedPrice_bounds _ _ _ _ _ _ (g.time_increasing N hN i) haLo.le hqLo
    g.input.a (g.density.jet 0) g.input.smooth_a.continuous (g.density.continuous 0)
  · intro t ht
    exact hab t ⟨(g.time_mem N hN i.castSucc).1.trans ht.1,
      ht.2.trans (g.time_mem N hN i.succ).2⟩
  · intro t ht
    exact hqb t ⟨(g.time_mem N hN i.castSucc).1.trans ht.1,
      ht.2.trans (g.time_mem N hN i.succ).2⟩

def fluxTimeRate (g : ClassicalPeriodicScalarCurve) (tx : ℝ × ℝ) : ℝ :=
  partialX g.input.a tx*g.density.jet 0 tx+
    g.input.a tx*((scalarProductJet g.input.a g.density.jet 2 tx+
      scalarProductJet g.input.a g.density.jet 1 tx)/2)

theorem fluxTimeRate_continuous (g : ClassicalPeriodicScalarCurve) : Continuous g.fluxTimeRate :=
  ((smooth_partialX _ g.input.smooth_a).continuous.mul (g.density.continuous 0)).add
    (g.input.smooth_a.continuous.mul
      (((g.density.fluxJet_continuous 2).add (g.density.fluxJet_continuous 1)).div_const 2))

theorem fluxTimeRate_periodic (g : ClassicalPeriodicScalarCurve) (t : ℝ) :
    Function.Periodic (fun x => g.fluxTimeRate (t,x)) g.input.L := by
  intro x
  dsimp only [fluxTimeRate]
  rw [show partialX g.input.a (t,x+g.input.L)=partialX g.input.a (t,x) from
      partialX_spatial_periodic _ g.input.smooth_a _ g.input.periodic_a t x,
    show g.density.jet 0 (t,x+g.input.L)=g.density.jet 0 (t,x) from g.density.periodic 0 t x,
    show g.input.a (t,x+g.input.L)=g.input.a (t,x) from g.input.periodic_a t x,
    show scalarProductJet g.input.a g.density.jet 2 (t,x+g.input.L)=
      scalarProductJet g.input.a g.density.jet 2 (t,x) from
      scalarProductJet_periodic _ _ g.input.smooth_a g.input.periodic_a _ g.density.periodic 2 t x,
    show scalarProductJet g.input.a g.density.jet 1 (t,x+g.input.L)=
      scalarProductJet g.input.a g.density.jet 1 (t,x) from
      scalarProductJet_periodic _ _ g.input.smooth_a g.input.periodic_a _ g.density.periodic 1 t x]

theorem flux_hasDerivWithinAt_time (g : ClassicalPeriodicScalarCurve)
    (t x : ℝ) (ht : t∈Icc 0 g.input.T) :
    HasDerivWithinAt (fun s => g.input.a (s,x)*g.density.jet 0 (s,x))
      (g.fluxTimeRate (t,x)) (Icc 0 g.input.T) t :=
  (smooth_slice_derivative_x _ g.input.smooth_a t x).hasDerivWithinAt.mul
    (g.density.time_equation 0 t ht x)

/-- Consistency does not require a smooth extension across t=0 or T.
Only the genuine within-interval derivatives and compact scalar bounds
enter the constant. It may depend on the fixed approximation torus. -/
theorem grid_price_uniform_consistency (g : ClassicalPeriodicScalarCurve) :
    ∃ C : ℝ, 0≤C ∧ ∀ N (hN : 0<N) (i : Fin N) x,
      |(g.averagedCoeff N hN i).a x-g.input.a (g.time N i.succ,x)|≤C*g.tau N := by
  obtain ⟨qLo,_,hqLo,_,hqb⟩ := positive_periodic_cylinder_bounds g.input.T g.input.L g.input.hL
    (g.density.jet 0) (g.density.continuous 0) g.density.positive (g.density.periodic 0)
  obtain ⟨B,hB,hder⟩ := periodic_cylinder_abs_bound g.input.T g.input.L g.input.hL
    g.fluxTimeRate g.fluxTimeRate_continuous g.fluxTimeRate_periodic
  refine ⟨B/qLo,div_nonneg hB hqLo.le,?_⟩
  intro N hN i x
  let l := g.time N i.castSucc
  let r := g.time N i.succ
  have hlr : l<r := g.time_increasing N hN i
  have hsub : Icc l r⊆Icc 0 g.input.T := fun u hu =>
    ⟨(g.time_mem N hN i.castSucc).1.trans hu.1,hu.2.trans (g.time_mem N hN i.succ).2⟩
  have hosc : ∀ s∈Icc l r, ∀ y,
      |g.input.a (s,y)*g.density.jet 0 (s,y)-g.input.a (r,y)*g.density.jet 0 (r,y)|≤B*g.tau N := by
    intro s hs y
    have hd (u : ℝ) (hu : u∈Icc l r) :=
      (g.flux_hasDerivWithinAt_time u y (hsub hu)).mono hsub
    have hb (u : ℝ) (hu : u∈Icc l r) : ‖g.fluxTimeRate (u,y)‖≤B := hder u (hsub hu) y
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc l r)
      (show r∈Icc l r from ⟨hlr.le,le_rfl⟩) hs
    have hdif : |s-r|≤r-l := by rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]; linarith [hs.1]
    calc
      _ ≤ B*|s-r| := by simpa only [Real.norm_eq_abs] using hh
      _ ≤ B*(r-l) := mul_le_mul_of_nonneg_left hdif hB
      _ = B*g.tau N := by rw [g.time_step N i]
  have hh := averagedPrice_error_bound l r (B*g.tau N) hlr g.input.a (g.density.jet 0)
    g.input.smooth_a.continuous (g.density.continuous 0)
    (g.density.positive r (g.time_mem N hN i.succ)) hosc x
  change |averagedPrice l r g.input.a (g.density.jet 0) x-g.input.a (r,x)|≤_
  refine hh.trans ?_
  have hb := div_le_div_of_nonneg_left (mul_nonneg hB (g.tau_positive N hN).le) hqLo
    (hqb r (g.time_mem N hN i.succ) x).1
  convert hb using 1 <;> ring

end ClassicalPeriodicScalarCurve
end
end LSV
