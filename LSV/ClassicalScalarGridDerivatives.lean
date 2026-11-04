import LSV.ClassicalScalarGridBounds

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarCurve

/-- The spatial C2 bounds needed by the nonlinear entropy sources are
uniform over the time grids. Joint C-infinity in time is not an input. -/
theorem grid_price_uniform_derivative_bounds (g : ClassicalPeriodicScalarCurve) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ N (hN : 0 < N) (i : Fin N) x,
        |(g.averagedCoeff N hN i).a x| ≤ C0 ∧
        |deriv (g.averagedCoeff N hN i).a x| ≤ C1 ∧
        |deriv (deriv (g.averagedCoeff N hN i).a) x| ≤ C2 := by
  let F := scalarProductJet g.input.a g.density.jet
  have hc (k : ℕ) := g.density.fluxJet_continuous k
  have hp (k : ℕ) := scalarProductJet_periodic _ _ g.input.smooth_a g.input.periodic_a
    _ g.density.periodic k
  have hd (k : ℕ) := g.density.fluxJet_spatial k
  obtain ⟨_,C0,_,hC0,hcoeff⟩ := g.grid_price_uniform_ellipticity
  obtain ⟨c,_,hc0,_,hqb⟩ := positive_periodic_cylinder_bounds g.input.T g.input.L g.input.hL
    (g.density.jet 0) (g.density.continuous 0) g.density.positive (g.density.periodic 0)
  obtain ⟨Q1,hQ1,hqb1⟩ := periodic_cylinder_abs_bound g.input.T g.input.L g.input.hL
    (g.density.jet 1) (g.density.continuous 1) (g.density.periodic 1)
  obtain ⟨Q2,hQ2,hqb2⟩ := periodic_cylinder_abs_bound g.input.T g.input.L g.input.hL
    (g.density.jet 2) (g.density.continuous 2) (g.density.periodic 2)
  obtain ⟨U1,hU1,hUb1⟩ := periodic_cylinder_abs_bound g.input.T g.input.L g.input.hL (F 1) (hc 1) (hp 1)
  obtain ⟨U2,hU2,hUb2⟩ := periodic_cylinder_abs_bound g.input.T g.input.L g.input.hL (F 2) (hc 2) (hp 2)
  let C1 := (U1+C0*Q1)/c
  let C2 := (U2+2*C1*Q1+C0*Q2)/c
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  refine ⟨C0,C1,C2,hC0.le,hC1,hC2,?_⟩
  intro N hN i
  let l := g.time N i.castSucc
  let r := g.time N i.succ
  let A := (g.averagedCoeff N hN i).a
  let Q := fun x => (g.density.jet 0) (r,x)
  let U := timeAverage l r (F 0)
  have hlr : l < r := g.time_increasing N hN i
  have hrmem : r ∈ Icc 0 g.input.T := g.time_mem N hN i.succ
  have hA : ContDiff ℝ ∞ A := (g.averagedCoeff N hN i).sa
  have hQ : ContDiff ℝ ∞ Q := g.density.smooth_space 0 r
  have hU : ContDiff ℝ ∞ U := (timeSliceIntegral_jet_smooth l r F hc hd 0).div_const (r-l)
  have hprod : (fun x => A x*Q x)=U := averagedPrice_flux l r g.input.a (g.density.jet 0) (g.density.positive r hrmem)
  have hqc : ∀ x, c ≤ Q x := fun x => (hqb r hrmem x).1
  have hAb : ∀ x, |A x| ≤ C0 := fun x => by
    rw [abs_of_pos ((g.averagedCoeff N hN i).pa x)]
    exact (hcoeff N hN i x).2
  have hQd : deriv Q=(fun x => g.density.jet 1 (r,x)) :=
    funext (fun x => (g.density.spatial 0 r x).deriv)
  have hQdd : deriv (deriv Q)=(fun x => g.density.jet 2 (r,x)) := by
    rw [hQd]
    exact funext (fun x => (g.density.spatial 1 r x).deriv)
  have hQb1 : ∀ x, |deriv Q x|≤Q1 := by rw [hQd]; exact hqb1 r hrmem
  have hQb2 : ∀ x, |deriv (deriv Q) x|≤Q2 := by rw [hQdd]; exact hqb2 r hrmem
  have hUd (k : ℕ) : deriv (timeAverage l r (F k))=timeAverage l r (F (k+1)) :=
    funext (fun x => ((timeSliceIntegral_jet_derivative l r F hc hd k x).div_const (r-l)).deriv)
  have htime (s : ℝ) (hs : s ∈ Icc l r) : s ∈ Icc 0 g.input.T :=
    ⟨(g.time_mem N hN i.castSucc).1.trans hs.1,hs.2.trans hrmem.2⟩
  have hUb1' : ∀ x, |deriv U x| ≤ U1 := by
    change ∀ x, |deriv (timeAverage l r (F 0)) x| ≤ U1
    rw [hUd 0]
    exact timeAverage_abs_bound l r U1 hlr _ (hc 1) (fun s hs => hUb1 s (htime s hs))
  have hUb2' : ∀ x, |deriv (deriv U) x| ≤ U2 := by
    change ∀ x, |deriv (deriv (timeAverage l r (F 0))) x| ≤ U2
    rw [hUd 0,hUd 1]
    exact timeAverage_abs_bound l r U2 hlr _ (hc 2) (fun s hs => hUb2 s (htime s hs))
  have hA1 : ∀ x, |deriv A x| ≤ C1 :=
    smooth_quotient_first_bound A Q U hA hQ hU hprod c C0 Q1 U1 hc0 hC0.le hQ1 hqc hAb hQb1 hUb1'
  intro x
  exact ⟨hAb x,hA1 x,
    smooth_quotient_second_bound A Q U hA hQ hU hprod c C0 C1 Q1 Q2 U2 hc0 hC0.le hC1 hQ1
      hqc hAb hA1 hQb1 hQb2 hUb2' x⟩
end ClassicalPeriodicScalarCurve
end
end LSV
