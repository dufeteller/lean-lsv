import LSV.PeriodicGeneratorBounds

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
namespace TorusLSVData

/-- The test seminorm bound is obtained from compactness of its actual
first and second derivatives, not supplied as an abstract norm axiom. -/
theorem exists_test_derivative_bound (d : TorusLSVData) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ∃ M : ℝ, 0 ≤ M ∧ d.TestDerivativeBound φ M := by
  obtain ⟨Cx,hCx,hx⟩ := exists_rectangle_abs_bound d.Lx d.Ly _ (smooth_partialX _ hφ).continuous
  obtain ⟨Cxx,hCxx,hxx⟩ := exists_rectangle_abs_bound d.Lx d.Ly _ (smooth_partialX _ (smooth_partialX _ hφ)).continuous
  obtain ⟨Cyx,hCyx,hyx⟩ := exists_rectangle_abs_bound d.Lx d.Ly _ (smooth_partialY _ (smooth_partialX _ hφ)).continuous
  obtain ⟨Cyy,hCyy,hyy⟩ := exists_rectangle_abs_bound d.Lx d.Ly _ (smooth_partialY _ (smooth_partialY _ hφ)).continuous
  obtain ⟨Cy,hCy,hy⟩ := exists_rectangle_abs_bound d.Lx d.Ly _ (smooth_partialY _ hφ).continuous
  refine ⟨Cx+Cxx+Cyx+Cyy+Cy,by positivity,?_⟩
  intro z hz
  have hx' := hx z hz
  have hxx' := hxx z hz
  have hyx' := hyx z hz
  have hyy' := hyy z hz
  have hy' := hy z hz
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
end TorusLSVData

namespace SmoothPeriodicScalarCurve

/-- A common generator bound derived from scalar ellipticity, primitive
eta,b envelopes, calibration and exact mass. It is independent of the
joint density, N,m,kappa and the choice of the test. -/
theorem grid_operator_uniform_bound (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ N (hN : 0 < N) (i : Fin N) (e : TorusLSVData),
      e.Lx=g.initial.Lx → e.Ly=g.initial.Ly →
      e.rho=(g.coeff (g.time N i.succ)).rho → e.eta=(g.coeff (g.time N i.succ)).eta →
      e.b=(g.coeff (g.time N i.succ)).b → e.a=(g.averagedCoeff N hN i).a →
      e.q=(fun x => g.q (g.time N i.succ,x)) →
      ∀ φ M, ContDiff ℝ ∞ φ → PeriodicXY φ g.initial.Lx g.initial.Ly →
        0 ≤ M → g.initial.TestDerivativeBound φ M →
        |rectIntegral e.Lx e.Ly (fun x y => φ (x,y)*e.operator (x,y))| ≤ M*Q := by
  obtain ⟨_,aMax,_,haMax,hab⟩ := g.grid_price_uniform_ellipticity
  have hetaPer : ∀ t, Function.Periodic (fun y => g.timeEta (t,y)) g.initial.Ly := by
    intro t
    have hh := (g.coeff t).per_eta
    rw [g.coeffLy] at hh
    exact hh
  obtain ⟨_,etaMax,_,hEtaMax,hEta⟩ := positive_periodic_cylinder_bounds g.T g.initial.Ly g.initial.hLy
    g.timeEta hg.eta.continuous (fun t _ y => (g.coeff t).peta y) hetaPer
  have hbPer : ∀ t, Function.Periodic (fun y => g.timeDrift (t,y)) g.initial.Ly := by
    intro t
    have hh := (g.coeff t).per_b
    rw [g.coeffLy] at hh
    exact hh
  obtain ⟨bMax,hBMax,hb⟩ := periodic_cylinder_abs_bound g.T g.initial.Ly g.initial.hLy
    g.timeDrift hg.drift.continuous hbPer
  let Q := (1+etaMax/2)*aMax+etaMax/2+etaMax^2/2+bMax
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨Q,hQ,?_⟩
  intro N hN i e hLx hLy hrho heta heb hea heq φ M hφ hpφ hM hTest
  have ht := g.time_mem N hN i.succ
  have hmass : rectIntegral e.Lx e.Ly (fun x y => e.p (x,y))=1 := by
    change (∫ x in Icc 0 e.Lx, e.q x)=1
    rw [hLx,heq]
    exact g.mass_q _ ht
  have hper : PeriodicXY φ e.Lx e.Ly := by rw [hLx,hLy]; exact hpφ
  have hbound : e.TestDerivativeBound φ M := by
    intro z hz
    exact hTest z (by simpa only [hLx,hLy] using hz)
  have hh := e.operator_test_uniform_bound φ hφ hper M aMax etaMax bMax hM hEtaMax.le hBMax
    (fun x _ => by rw [hea]; exact (hab N hN i x).2)
    (fun y _ => by rw [heta]; exact (hEta _ ht y).2)
    (fun y _ => by rw [heb]; exact hb _ ht y)
    (fun z _ => by rw [hrho]; exact (g.correlation _ ht z).trans g.rhoStar_lt_one.le) hbound
  rw [hmass,mul_one] at hh
  exact hh

/-- Instantiation on the actual stored trajectory, not a separately
postulated curve satisfying a weak equation. -/
theorem trajectory_operator_uniform_bound (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ N (hN : 0 < N) m κ (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ),
      ∀ φ M, ContDiff ℝ ∞ φ → PeriodicXY φ g.initial.Lx g.initial.Ly →
        0 ≤ M → g.initial.TestDerivativeBound φ M →
        ∀ i : Fin N, |rectIntegral g.initial.Lx g.initial.Ly (fun x y => φ (x,y)*(s.D i.succ).operator (x,y))| ≤ M*Q := by
  obtain ⟨Q,hQ,hb⟩ := g.grid_operator_uniform_bound hg
  refine ⟨Q,hQ,?_⟩
  intro N hN m κ s φ M hφ hpφ hM hTest i
  have hh := hb N hN i (s.D i.succ) (s.profile i.succ).1 (s.profile i.succ).2.1
  have hrep := s.candidate_eq i
  have hrho : (s.D i.succ).rho=(g.coeff (g.time N i.succ)).rho := by rw [hrep]; rfl
  have heta : (s.D i.succ).eta=(g.coeff (g.time N i.succ)).eta := by rw [hrep]; rfl
  have heb : (s.D i.succ).b=(g.coeff (g.time N i.succ)).b := by rw [hrep]; rfl
  have hea : (s.D i.succ).a=(g.averagedCoeff N hN i).a := by rw [hrep]; rfl
  have hs := hh hrho heta heb hea (s.profile i.succ).2.2 φ M hφ hpφ hM hTest
  rw [(s.profile i.succ).1,(s.profile i.succ).2.1] at hs
  exact hs
end SmoothPeriodicScalarCurve
end
end LSV
