import LSV.SmoothFactorTimeProfile

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

namespace TorusLSVData

def entropySource (e : TorusLSVData) (rhoStar : ℝ) : ℝ :=
  (2*e.sourceH+e.sourceJ/2+e.sourceHx/2)/(1-rhoStar)
end TorusLSVData

namespace SmoothPeriodicScalarCurve

/-- A single entropy source constant for every time grid and every joint
candidate. Its construction uses only primitive smooth coefficient curves
and the independent scalar solution. No joint-source bound is assumed. -/
theorem grid_sources_uniform (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ N (hN : 0 < N) (i : Fin N) (e : TorusLSVData),
      e.Lx=g.initial.Lx → e.Ly=g.initial.Ly →
      e.V=(g.coeff (g.time N i.succ)).V → e.rho=(g.coeff (g.time N i.succ)).rho →
      e.eta=(g.coeff (g.time N i.succ)).eta → e.b=(g.coeff (g.time N i.succ)).b →
      e.a=(g.averagedCoeff N hN i).a → e.q=(fun x => g.q (g.time N i.succ,x)) →
      e.entropySource g.rhoStar ≤ G := by
  obtain ⟨CV,CI,CL,CH,hCV,hCI,hCL,hCH,hfactor⟩ := g.time_factor_source_envelopes hg
  obtain ⟨CJ,hCJ,hprice⟩ := g.actual_candidate_price_source_bound
  obtain ⟨_,CA,_,hCA,hupper⟩ := g.grid_price_uniform_ellipticity
  let G := (2*CH+(CJ*(CV*CI))/2+(CA*(4*CL^2))/2)/(1-g.rhoStar)
  have hgap : 0 < 1-g.rhoStar := sub_pos.mpr g.rhoStar_lt_one
  refine ⟨G,by dsimp [G]; positivity,?_⟩
  intro N hN i e hLx hLy hV hrho heta hb ha hq
  let t := g.time N i.succ
  have htime : t ∈ Icc 0 g.T := g.time_mem N hN i.succ
  have hrect : ∀ z ∈ fundamentalRectangle e.Lx e.Ly,
      z ∈ fundamentalRectangle g.initial.Lx g.initial.Ly := by
    intro z hz
    simpa only [hLx,hLy] using hz
  have hk : e.k=(fun z => g.timeK (t,z)) := by
    funext z
    simp only [TorusLSVData.k,timeK,hV,hrho,heta,t]
  have hd : e.driftRem=(fun y => g.timeDriftRem (t,y)) := by
    funext y
    simp only [TorusLSVData.driftRem,timeDriftRem,hb,heta,t]
  have hL : e.ellX=(fun z => g.timeLogX (t,z)) := by
    funext z
    simp only [TorusLSVData.ellX,timeLogX,hV,t]
  have hmass : (∫ x in Icc 0 e.Lx, e.q x)=1 := by
    rw [hLx,hq]
    exact g.mass_q t htime
  have hHu := e.sourceH_upper_on CH (fun z hz => by
    rw [hk,hd]
    exact (hfactor t htime z (hrect z hz)).2.2.2)
  have hJu := e.sourceJ_upper_on CV CI CJ hCV hCJ
    (fun z hz => by rw [hV]; exact (hfactor t htime z (hrect z hz)).1)
    (fun z hz => by rw [hV]; exact (hfactor t htime z (hrect z hz)).2.1)
    (fun x _ => hprice N hN i e ha hq x)
  have hXu := e.sourceHx_upper_on CA CL hCA.le hCL
    (fun x _ => by rw [ha]; exact (hupper N hN i x).2)
    (fun z hz => by rw [hL]; exact (hfactor t htime z (hrect z hz)).2.2.1)
  rw [hmass,mul_one] at hHu hJu hXu
  have hnum : 2*e.sourceH+e.sourceJ/2+e.sourceHx/2 ≤ 2*CH+(CJ*(CV*CI))/2+(CA*(4*CL^2))/2 := by
    linarith
  exact div_le_div_of_nonneg_right hnum hgap.le

/-- Instantiation on every actual finite Fourier candidate. -/
theorem fourier_candidate_sources_uniform (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ N (hN : 0 < N) m (i : Fin N)
      (c : (g.toScalarGrid N hN).Coefficients m),
      ((g.toScalarGrid N hN).candidate m i c).entropySource g.rhoStar ≤ G := by
  obtain ⟨G,hG,hsource⟩ := g.grid_sources_uniform hg
  refine ⟨G,hG,?_⟩
  intro N hN m i c
  apply hsource N hN i
  · exact g.coeffLx _
  · exact g.coeffLy _
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (g.toScalarGrid N hN).candidate_marginal m i c

/-- The source bound applies to every constructed transition, by its
proved finite-step candidate representation. -/
theorem solved_grid_sources_uniform (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ N (hN : 0 < N) m κ (D : Fin (N+1) → TorusLSVData),
      (∀ i : Fin N, (g.toScalarGrid N hN).Step m κ i (D i.castSucc) (D i.succ)) →
      ∀ i : Fin N, (D i.succ).entropySource g.rhoStar ≤ G := by
  obtain ⟨G,hG,hcandidate⟩ := g.fourier_candidate_sources_uniform hg
  refine ⟨G,hG,?_⟩
  intro N hN m κ D hsteps i
  obtain ⟨c,he,_,_⟩ := hsteps i
  rw [he]
  exact hcandidate N hN m i c
end SmoothPeriodicScalarCurve
end
end LSV
