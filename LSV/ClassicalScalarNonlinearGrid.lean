import LSV.ClassicalScalarTimeAveraging

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The nonlinear finite systems only require classical spatial jets and
one-sided time evolution on the physical interval. The scalar density is
the one already constructed from primitive scalar input. -/
structure ClassicalPeriodicScalarCurve where
  input : SmoothPeriodicScalarInput
  density : ClassicalPeriodicScalarDensity input
  initial : TorusLSVData
  initialLx : initial.Lx=input.L
  initial_q : initial.q=input.r
  coeff : ℝ → PeriodicLSVCoefficients
  coeffLx : ∀ t, (coeff t).Lx=initial.Lx
  coeffLy : ∀ t, (coeff t).Ly=initial.Ly
  coeff_a : ∀ t, (coeff t).a=(fun x => input.a (t,x))
  rhoStar : ℝ
  rhoStar_lt_one : rhoStar<1
  correlation : ∀ t∈Icc 0 input.T, ∀ z, |(coeff t).rho z|≤rhoStar

namespace ClassicalPeriodicScalarCurve

def tau (g : ClassicalPeriodicScalarCurve) (N : ℕ) : ℝ := g.input.T/(N:ℝ)
def time (g : ClassicalPeriodicScalarCurve) (N : ℕ) (k : Fin (N+1)) : ℝ :=
  (k.val:ℝ)*g.tau N

theorem tau_positive (g : ClassicalPeriodicScalarCurve) (N : ℕ) (hN : 0<N) : 0<g.tau N :=
  div_pos g.input.hT (Nat.cast_pos.mpr hN)

theorem time_mem (g : ClassicalPeriodicScalarCurve) (N : ℕ) (hN : 0<N) (k : Fin (N+1)) :
    g.time N k∈Icc 0 g.input.T := by
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hk : (k.val:ℝ)≤N := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (g.tau_positive N hN).le
  · dsimp [time,tau]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn).mpr
    nlinarith [g.input.hT]

theorem time_step (g : ClassicalPeriodicScalarCurve) (N : ℕ) (i : Fin N) :
    g.time N i.succ-g.time N i.castSucc=g.tau N := by
  simp only [time,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  ring

theorem time_increasing (g : ClassicalPeriodicScalarCurve) (N : ℕ) (hN : 0<N) (i : Fin N) :
    g.time N i.castSucc<g.time N i.succ := by
  have h := g.tau_positive N hN
  rw [← g.time_step N i] at h
  exact sub_pos.mp h

/-- The exact integrated flux replaces only a. The original factor,
price-dependent variance and correlation of the nonlinear step are retained. -/
def averagedCoeff (g : ClassicalPeriodicScalarCurve) (N : ℕ) (hN : 0<N) (i : Fin N) :
    PeriodicLSVCoefficients :=
  { g.coeff (g.time N i.succ) with
    a := averagedPrice (g.time N i.castSucc) (g.time N i.succ) g.input.a (g.density.jet 0)
    sa := g.density.averagedPrice_smooth _ _ (g.time_increasing N hN i) (g.time_mem N hN _)
    pa := averagedPrice_positive _ _ (g.time_increasing N hN i) _ _
      g.input.smooth_a.continuous (g.density.continuous 0)
      (fun t _ x => g.input.positive_a (t,x))
      (fun t ht x => g.density.positive t
        ⟨(g.time_mem N hN i.castSucc).1.trans ht.1,ht.2.trans (g.time_mem N hN i.succ).2⟩ x)
    per_a := by
      rw [g.coeffLx,g.initialLx]
      exact averagedPrice_periodic _ _ _ _ _ g.input.periodic_a (g.density.periodic 0) }

/-- Feed the existing nonlinear solver with the actual constructed q.
Every scalar-step identity is proved by FTC and differentiation under the
time integral. No time extension, future joint density or score is assumed. -/
def toScalarGrid (g : ClassicalPeriodicScalarCurve) (N : ℕ) (hN : 0<N) : PeriodicScalarGrid N where
  initial := g.initial
  coeff := g.averagedCoeff N hN
  coeffLx := fun i => g.coeffLx _
  coeffLy := fun i => g.coeffLy _
  q := fun k x => g.density.jet 0 (g.time N k,x)
  smooth_q := fun k => g.density.smooth_space 0 _
  positive_q := fun k => g.density.positive _ (g.time_mem N hN k)
  periodic_q := fun k => by rw [g.initialLx]; exact g.density.periodic 0 _
  mass_q := fun k => by rw [g.initialLx]; exact g.density.mass _ (g.time_mem N hN k)
  initial_q := by
    funext x
    simp only [time,Fin.val_zero,Nat.cast_zero,zero_mul]
    rw [g.density.initial,g.initial_q]
  tau := g.tau N
  positive_tau := g.tau_positive N hN
  scalar_step := by
    intro i x
    have hs := g.density.averagedPrice_exact_step _ _ (g.time_increasing N hN i)
      (g.time_mem N hN i.castSucc) (g.time_mem N hN i.succ) x
    rw [g.time_step N i] at hs
    exact hs
  rhoStar := g.rhoStar
  rhoStar_lt_one := g.rhoStar_lt_one
  correlation := fun i => g.correlation _ (g.time_mem N hN i.succ)

theorem finite_fourier_grid_exists (g : ClassicalPeriodicScalarCurve)
    (N : ℕ) (hN : 0<N) (m : ℕ) (κ : ℝ) (hκ : 0<κ) :
    ∃ D : Fin (N+1) → TorusLSVData,
      D 0=g.initial ∧
      (∀ k, (D k).Lx=g.initial.Lx ∧ (D k).Ly=g.initial.Ly ∧
        (D k).q=(fun x => g.density.jet 0 (g.time N k,x))) ∧
      (∀ k, rectIntegral g.initial.Lx g.initial.Ly (fun x y => (D k).p (x,y))=1) ∧
      ∀ i : Fin N, (g.toScalarGrid N hN).Step m κ i (D i.castSucc) (D i.succ) :=
  (g.toScalarGrid N hN).finite_periodic_grid_exists m κ hκ

end ClassicalPeriodicScalarCurve
end
end LSV
