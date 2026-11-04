import LSV.UniformGridFisher
import LSV.Classical.FiniteGridUniformEnergy

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

theorem factor_diffusion_uniform_lower (g : ClassicalPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 g.T, ∀ y, c ≤ (g.coeff t).eta y := by
  have hper : ∀ t, Function.Periodic (fun y => g.timeEta (t,y)) g.initial.Ly := by
    intro t
    have hh := (g.coeff t).per_eta
    rw [g.coeffLy] at hh
    exact hh
  obtain ⟨c,_,hc,_,hb⟩ := positive_periodic_cylinder_bounds g.T g.initial.Ly g.initial.hLy
    g.timeEta hg.eta.continuous (fun t _ y => (g.coeff t).peta y) hper
  exact ⟨c,hc,fun t ht y => (hb t ht y).1⟩

/-- Fisher constants depend only on the fixed smooth scalar/factor curves,
never on the grid, Fourier dimension or candidate density. -/
theorem candidate_fisher_uniform_bound (g : ClassicalPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ N (hN : 0 < N) (i : Fin N) (e : TorusLSVData),
      e.Lx=g.initial.Lx → e.Ly=g.initial.Ly →
      e.V=(g.coeff (g.time N i.succ)).V → e.eta=(g.coeff (g.time N i.succ)).eta →
      e.a=(g.averagedCoeff N hN i).a → e.q=(fun x => g.q (g.time N i.succ,x)) →
      e.priceFisher+e.factorFisher ≤ K*e.dissipation+C := by
  obtain ⟨amin,_,ha,_,hab⟩ := g.grid_price_uniform_ellipticity
  obtain ⟨CV,CI,_,_,hCV,hCI,_,_,hv⟩ := g.time_factor_source_envelopes hg
  obtain ⟨CS,hCS,hSb⟩ := g.endpoint_score_uniform_bound
  obtain ⟨etaMin,hEta,hetab⟩ := g.factor_diffusion_uniform_lower hg
  let K := 2*(CV*CI)/amin+1/etaMin^2
  let C := 2*CS^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,C,hK,by dsimp [C]; positivity,?_⟩
  intro N hN i e hLx hLy hV heta hea heq
  let t := g.time N i.succ
  have htime : t ∈ Icc 0 g.T := g.time_mem N hN i.succ
  have hrect : ∀ z ∈ fundamentalRectangle e.Lx e.Ly,
      z ∈ fundamentalRectangle g.initial.Lx g.initial.Ly := by
    intro z hz
    simpa only [hLx,hLy] using hz
  have hmass : rectIntegral e.Lx e.Ly (fun x y => e.p (x,y))=1 := by
    change (∫ x in Icc 0 e.Lx, e.q x)=1
    rw [hLx,heq]
    exact g.mass_q t htime
  have hiw : ∀ z ∈ fundamentalRectangle e.Lx e.Ly, (e.w z)⁻¹ ≤ CV*CI :=
    e.inverse_w_upper_on CV CI hCV
      (fun z hz => by rw [hV]; exact (hv t htime z (hrect z hz)).1)
      (fun z hz => by rw [hV]; exact (hv t htime z (hrect z hz)).2.1)
  have hS : ∀ x ∈ Icc 0 e.Lx, |e.S x| ≤ CS := by
    intro x _
    have hdq : deriv e.q=(fun x => g.qx (t,x)) := by
      rw [heq]
      exact funext (fun x => (g.q_slice_derivative t x).deriv)
    have hs : e.S x=g.endpointScore N i x := by
      dsimp [TorusLSVData.S,endpointScore]
      rw [hdq,heq]
    rw [hs]
    exact hSb N hN i x
  have hx := e.priceFisher_bound amin (CV*CI) CS ha (mul_nonneg hCV hCI) hCS
    (fun x _ => by rw [hea]; exact (hab N hN i x).1) hiw hS
  have hy := e.factorFisher_bound etaMin hEta (fun y _ => by rw [heta]; exact hetab t htime y)
  rw [hmass,mul_one] at hx
  calc
    _ ≤ ((2*(CV*CI)/amin)*e.dissipation+2*CS^2)+e.dissipation/etaMin^2 := add_le_add hx hy
    _ = K*e.dissipation+C := by dsimp [K,C]; ring

/-- Application to every true Fourier candidate, using the actual density
marginal identity rather than an independent probability constraint. -/
theorem fourier_candidate_fisher_uniform (g : ClassicalPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ N (hN : 0 < N) m (i : Fin N)
      (c : (g.toScalarGrid N hN).Coefficients m),
      ((g.toScalarGrid N hN).candidate m i c).priceFisher+
      ((g.toScalarGrid N hN).candidate m i c).factorFisher ≤
        K*((g.toScalarGrid N hN).candidate m i c).dissipation+C := by
  obtain ⟨K,C,hK,hC,hb⟩ := g.candidate_fisher_uniform_bound hg
  refine ⟨K,C,hK,hC,?_⟩
  intro N hN m i c
  apply hb N hN i
  · exact g.coeffLx _
  · exact g.coeffLy _
  · rfl
  · rfl
  · rfl
  · exact (g.toScalarGrid N hN).candidate_marginal m i c

/-- The same estimate holds for every solved transition by its proved
representation as a finite entropy candidate. -/
theorem solved_grid_fisher_uniform (g : ClassicalPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ N (hN : 0 < N) m κ (D : Fin (N+1) → TorusLSVData),
      (∀ i : Fin N, (g.toScalarGrid N hN).Step m κ i (D i.castSucc) (D i.succ)) →
      ∀ i : Fin N, (D i.succ).priceFisher+(D i.succ).factorFisher ≤ K*(D i.succ).dissipation+C := by
  obtain ⟨K,C,hK,hC,hb⟩ := g.fourier_candidate_fisher_uniform hg
  refine ⟨K,C,hK,hC,?_⟩
  intro N hN m κ D hsteps i
  obtain ⟨c,he,_,_⟩ := hsteps i
  rw [he]
  exact hb N hN m i c
end ClassicalPeriodicScalarCurve
end
end LSV
