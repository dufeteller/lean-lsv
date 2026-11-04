import LSV.ScalarTimeAveraging

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- Auxiliary smooth scalar stage on a fixed torus. Only the INITIAL joint
density is present; positive-time data are scalar. This structure is not a
substitute for proving scalar existence under the book's Borel assumptions. -/
structure SmoothPeriodicScalarCurve where
  initial : TorusLSVData
  T : ℝ
  positive_T : 0 < T
  a : ℝ × ℝ → ℝ
  q : ℝ × ℝ → ℝ
  smooth_a : ContDiff ℝ ∞ a
  smooth_q : ContDiff ℝ ∞ q
  coeff : ℝ → PeriodicLSVCoefficients
  coeffLx : ∀ t, (coeff t).Lx=initial.Lx
  coeffLy : ∀ t, (coeff t).Ly=initial.Ly
  coeff_a : ∀ t, (coeff t).a=(fun x => a (t,x))
  positive_q : ∀ t ∈ Icc 0 T, ∀ x, 0 < q (t,x)
  periodic_q : ∀ t, Function.Periodic (fun x => q (t,x)) initial.Lx
  initial_mass : rectIntegral initial.Lx initial.Ly (fun x y => initial.p (x,y))=1
  initial_q : (fun x => q (0,x))=initial.q
  scalar_pde : ∀ t ∈ Icc 0 T, ∀ x, partialX q (t,x)=scalarFluxKernel (fun w => a w*q w) (t,x)
  rhoStar : ℝ
  rhoStar_lt_one : rhoStar < 1
  correlation : ∀ t ∈ Icc 0 T, ∀ w, |(coeff t).rho w| ≤ rhoStar

namespace SmoothPeriodicScalarCurve

def tau (g : SmoothPeriodicScalarCurve) (N : ℕ) : ℝ := g.T/(N:ℝ)
def time (g : SmoothPeriodicScalarCurve) (N : ℕ) (k : Fin (N+1)) : ℝ := (k.val:ℝ)*g.tau N

theorem tau_positive (g : SmoothPeriodicScalarCurve) (N : ℕ) (hN : 0 < N) : 0 < g.tau N :=
  div_pos g.positive_T (Nat.cast_pos.mpr hN)

theorem time_mem (g : SmoothPeriodicScalarCurve) (N : ℕ) (hN : 0 < N) (k : Fin (N+1)) :
    g.time N k ∈ Icc 0 g.T := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hk : (k.val:ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (g.tau_positive N hN).le
  · dsimp [time,tau]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn).mpr
    nlinarith [g.positive_T]

theorem time_step (g : SmoothPeriodicScalarCurve) (N : ℕ) (i : Fin N) :
    g.time N i.succ-g.time N i.castSucc=g.tau N := by
  simp only [time,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  ring

theorem time_increasing (g : SmoothPeriodicScalarCurve) (N : ℕ) (hN : 0 < N) (i : Fin N) :
    g.time N i.castSucc < g.time N i.succ := by
  have hh := g.tau_positive N hN
  rw [← g.time_step N i] at hh
  exact sub_pos.mp hh

theorem positive_a (g : SmoothPeriodicScalarCurve) (t x : ℝ) : 0 < g.a (t,x) := by
  have hp := (g.coeff t).pa x
  rw [g.coeff_a t] at hp
  exact hp

theorem periodic_a (g : SmoothPeriodicScalarCurve) (t : ℝ) :
    Function.Periodic (fun x => g.a (t,x)) g.initial.Lx := by
  have hh := (g.coeff t).per_a
  rw [g.coeff_a t,g.coeffLx t] at hh
  exact hh

theorem mass_q (g : SmoothPeriodicScalarCurve) (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    (∫ x in Icc 0 g.initial.Lx, g.q (t,x))=1 := by
  have hper : ∀ s, Function.Periodic (fun x => g.a (s,x)*g.q (s,x)) g.initial.Lx := by
    intro s x
    change g.a (s,x+g.initial.Lx)*g.q (s,x+g.initial.Lx)=g.a (s,x)*g.q (s,x)
    rw [show g.a (s,x+g.initial.Lx)=g.a (s,x) from g.periodic_a s x,
      show g.q (s,x+g.initial.Lx)=g.q (s,x) from g.periodic_q s x]
  have hm := scalar_pde_preserves_mass 0 t g.initial.Lx ht.1 g.initial.hLx g.q
    (fun w => g.a w*g.q w) g.smooth_q (g.smooth_a.mul g.smooth_q) hper
    (fun s hs x => g.scalar_pde s ⟨hs.1,hs.2.trans ht.2⟩ x)
  rw [hm]
  have h0 : (fun x => g.q (0,x))=g.initial.q := g.initial_q
  rw [h0]
  exact g.initial_mass

/-- Replace only the price coefficient by the exact time average. -/
def averagedCoeff (g : SmoothPeriodicScalarCurve) (N : ℕ) (hN : 0 < N) (i : Fin N) :
    PeriodicLSVCoefficients :=
  { g.coeff (g.time N i.succ) with
    a := averagedPrice (g.time N i.castSucc) (g.time N i.succ) g.a g.q
    sa := averagedPrice_smooth _ _ (g.time_increasing N hN i) _ _ g.smooth_a g.smooth_q
      (g.positive_q _ (g.time_mem N hN _))
    pa := averagedPrice_positive _ _ (g.time_increasing N hN i) _ _ g.smooth_a.continuous g.smooth_q.continuous
      (fun t _ x => g.positive_a t x)
      (fun t ht x => g.positive_q t
        ⟨(g.time_mem N hN i.castSucc).1.trans ht.1,ht.2.trans (g.time_mem N hN i.succ).2⟩ x)
    per_a := by
      rw [g.coeffLx]
      exact averagedPrice_periodic _ _ _ g.a g.q g.periodic_a g.periodic_q }

/-- All scalar discrete identities are DERIVED from the independent scalar
PDE and actual compact time integrals. No scalar_step field is an input. -/
def toScalarGrid (g : SmoothPeriodicScalarCurve) (N : ℕ) (hN : 0 < N) : PeriodicScalarGrid N where
  initial := g.initial
  coeff := g.averagedCoeff N hN
  coeffLx := fun i => g.coeffLx _
  coeffLy := fun i => g.coeffLy _
  q := fun k x => g.q (g.time N k,x)
  smooth_q := fun k => g.smooth_q.comp (contDiff_const.prodMk contDiff_id)
  positive_q := fun k => g.positive_q _ (g.time_mem N hN k)
  periodic_q := fun k => g.periodic_q _
  mass_q := fun k => g.mass_q _ (g.time_mem N hN k)
  initial_q := by simpa only [time,Fin.val_zero,Nat.cast_zero,zero_mul] using g.initial_q
  tau := g.tau N
  positive_tau := g.tau_positive N hN
  scalar_step := by
    intro i x
    have hs := averagedPrice_exact_scalar_step _ _ (g.time_increasing N hN i) g.a g.q
      g.smooth_a g.smooth_q (g.positive_q _ (g.time_mem N hN i.succ))
      (fun t ht x => g.scalar_pde t
        ⟨(g.time_mem N hN i.castSucc).1.trans ht.1,ht.2.trans (g.time_mem N hN i.succ).2⟩ x) x
    rw [g.time_step N i] at hs
    exact hs
  rhoStar := g.rhoStar
  rhoStar_lt_one := g.rhoStar_lt_one
  correlation := fun i => g.correlation _ (g.time_mem N hN i.succ)

/-- A full finite grid of joint Fourier densities is constructed from a
smooth scalar PDE solution, not from assumed discrete marginal equations. -/
theorem finite_fourier_grid_from_scalar_curve (g : SmoothPeriodicScalarCurve)
    (N : ℕ) (hN : 0 < N) (m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ D : Fin (N+1) → TorusLSVData,
      D 0=g.initial ∧
      (∀ k, (D k).Lx=g.initial.Lx ∧ (D k).Ly=g.initial.Ly ∧
        (D k).q=(fun x => g.q (g.time N k,x))) ∧
      (∀ k, rectIntegral g.initial.Lx g.initial.Ly (fun x y => (D k).p (x,y))=1) ∧
      ∀ i : Fin N, (g.toScalarGrid N hN).Step m κ i (D i.castSucc) (D i.succ) :=
  (g.toScalarGrid N hN).finite_periodic_grid_exists m κ hκ
end SmoothPeriodicScalarCurve
end
end LSV
