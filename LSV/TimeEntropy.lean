import LSV.TorusEntropy

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace LSV
noncomputable section

/-- Joint continuity of a marginal with arbitrary finite-dimensional parameters. -/
theorem continuous_time_marginal (p : ℝ → ℝ × ℝ → ℝ)
    (hp : Continuous (Function.uncurry p)) (Ly : ℝ) :
    Continuous (fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly, p tx.1 (tx.2,y)) := by
  apply continuous_parametric_integral_of_continuous (μ := volume) (s := Icc 0 Ly) _ isCompact_Icc
  exact hp.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))

/-- A genuine temporal Leibniz rule on the spatial rectangle. Continuity on
compact neighbourhoods produces the dominating function internally. -/
theorem time_derivative_rectIntegral (F Ft : ℝ → ℝ × ℝ → ℝ) (Lx Ly t : ℝ)
    (hF : Continuous (Function.uncurry F)) (hFt : Continuous (Function.uncurry Ft))
    (hd : ∀ t z, HasDerivAt (fun s => F s z) (Ft t z) t) :
    HasDerivAt (fun s => rectIntegral Lx Ly (fun x y => F s (x,y)))
      (rectIntegral Lx Ly (fun x y => Ft t (x,y))) t := by
  apply hasDerivAt_integral_Icc
    (fun s x => ∫ y in Icc 0 Ly, F s (x,y))
    (fun s x => ∫ y in Icc 0 Ly, Ft s (x,y)) 0 Lx t
    (continuous_time_marginal F hF Ly) (continuous_time_marginal Ft hFt Ly)
  intro s x
  apply hasDerivAt_integral_Icc (fun r y => F r (x,y)) (fun r y => Ft r (x,y)) 0 Ly s
  · exact hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  · exact hFt.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  · intro r y; exact hd r (x,y)

/-- Temporal data only for the smooth auxiliary calculation. No time derivative
of any coefficient (including V) occurs. The marginal is constructed, not supplied. -/
structure SmoothEntropyCurve where
  Lx : ℝ
  Ly : ℝ
  hLy : 0 < Ly
  p : ℝ → ℝ × ℝ → ℝ
  pt : ℝ → ℝ × ℝ → ℝ
  cp : Continuous (Function.uncurry p)
  cpt : Continuous (Function.uncurry pt)
  positive : ∀ t z, 0 < p t z
  dt : ∀ t z, HasDerivAt (fun s => p s z) (pt t z) t

namespace SmoothEntropyCurve

def q (c : SmoothEntropyCurve) (t x : ℝ) : ℝ := ∫ y in Icc 0 c.Ly, c.p t (x,y)
def qt (c : SmoothEntropyCurve) (t x : ℝ) : ℝ := ∫ y in Icc 0 c.Ly, c.pt t (x,y)
def entropy (c : SmoothEntropyCurve) (t : ℝ) : ℝ :=
  rectIntegral c.Lx c.Ly (fun x y => c.p t (x,y)*Real.log (c.p t (x,y)/c.q t x))
def entropyRate (c : SmoothEntropyCurve) (t : ℝ) : ℝ :=
  rectIntegral c.Lx c.Ly (fun x y => c.pt t (x,y)*Real.log (c.p t (x,y)/c.q t x))

theorem continuous_q (c : SmoothEntropyCurve) : Continuous (Function.uncurry c.q) :=
  continuous_time_marginal c.p c.cp c.Ly
theorem continuous_qt (c : SmoothEntropyCurve) : Continuous (Function.uncurry c.qt) :=
  continuous_time_marginal c.pt c.cpt c.Ly

theorem q_pos (c : SmoothEntropyCurve) (t x : ℝ) : 0 < c.q t x := by
  have h := positive_period_integral (fun y => c.p t (x,y)) c.Ly c.hLy
    (c.cp.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    (fun y => c.positive t (x,y))
  simpa only [q,intervalIntegral.integral_of_le (le_of_lt c.hLy),← integral_Icc_eq_integral_Ioc] using h

theorem q_derivative (c : SmoothEntropyCurve) (t x : ℝ) :
    HasDerivAt (fun s => c.q s x) (c.qt t x) t :=
  hasDerivAt_integral_Icc (fun s y => c.p s (x,y)) (fun s y => c.pt s (x,y)) 0 c.Ly t
    (c.cp.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    (c.cpt.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    (fun s y => c.dt s (x,y))

def logratio (c : SmoothEntropyCurve) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.log (c.p t z/c.q t z.1)
def rawRate (c : SmoothEntropyCurve) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  c.pt t z*c.logratio t z+c.pt t z-c.p t z*(c.qt t z.1/c.q t z.1)

theorem continuous_logratio (c : SmoothEntropyCurve) : Continuous (Function.uncurry c.logratio) := by
  apply Continuous.log
  · exact c.cp.div (c.continuous_q.comp (continuous_fst.prodMk continuous_snd.fst))
      (fun z => ne_of_gt (c.q_pos z.1 z.2.1))
  · intro z
    exact ne_of_gt (div_pos (c.positive z.1 z.2) (c.q_pos z.1 z.2.1))

theorem continuous_rawRate (c : SmoothEntropyCurve) : Continuous (Function.uncurry c.rawRate) :=
  ((c.cpt.mul c.continuous_logratio).add c.cpt).sub
    (c.cp.mul ((c.continuous_qt.comp (continuous_fst.prodMk continuous_snd.fst)).div
      (c.continuous_q.comp (continuous_fst.prodMk continuous_snd.fst))
      (fun z => ne_of_gt (c.q_pos z.1 z.2.1))))

theorem density_entropy_derivative (c : SmoothEntropyCurve) (t : ℝ) (z : ℝ × ℝ) :
    HasDerivAt (fun s => c.p s z*c.logratio s z) (c.rawRate t z) t := by
  have hl := log_quotient_derivative (fun s => c.p s z) (fun s => c.q s z.1)
    (c.pt t z) (c.qt t z.1) t (c.dt t z) (c.q_derivative t z.1)
    (c.positive t z) (c.q_pos t z.1)
  have hh := (c.dt t z).mul hl
  convert hh using 1 <;> try rfl
  dsimp [rawRate,logratio]
  field_simp [ne_of_gt (c.positive t z)]
  <;> ring

/-- Cancellation of the derivative of the marginal; no conservation of total
mass or independently specified q_t is assumed. -/
theorem rawRate_integral (c : SmoothEntropyCurve) (t x : ℝ) :
    (∫ y in Icc 0 c.Ly, c.rawRate t (x,y)) =
      ∫ y in Icc 0 c.Ly, c.pt t (x,y)*c.logratio t (x,y) := by
  have hp : Continuous (fun y => c.p t (x,y)) :=
    c.cp.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have ht : Continuous (fun y => c.pt t (x,y)) :=
    c.cpt.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hl : Continuous (fun y => c.logratio t (x,y)) :=
    c.continuous_logratio.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hsum : Integrable (fun y => c.pt t (x,y)*c.logratio t (x,y)+c.pt t (x,y))
      (volume.restrict (Icc 0 c.Ly)) := ((ht.mul hl).add ht).integrableOn_Icc
  have hlast : Integrable (fun y => c.p t (x,y)*(c.qt t x/c.q t x))
      (volume.restrict (Icc 0 c.Ly)) := (hp.mul_const _).integrableOn_Icc
  have hfirst : Integrable (fun y => c.pt t (x,y)*c.logratio t (x,y))
      (volume.restrict (Icc 0 c.Ly)) := (ht.mul hl).integrableOn_Icc
  unfold rawRate
  rw [integral_sub hsum hlast,integral_add hfirst ht.integrableOn_Icc,
    integral_mul_const]
  change _+c.qt t x-c.q t x*(c.qt t x/c.q t x) = _
  field_simp [ne_of_gt (c.q_pos t x)]
  <;> ring

/-- Exact temporal chain rule for conditional entropy. This is derived by
Leibniz differentiation and the actual marginal cancellation. -/
theorem entropy_derivative (c : SmoothEntropyCurve) (t : ℝ) :
    HasDerivAt c.entropy (c.entropyRate t) t := by
  have hh := time_derivative_rectIntegral
    (fun t z => c.p t z*c.logratio t z) c.rawRate c.Lx c.Ly t
    (c.cp.mul c.continuous_logratio) c.continuous_rawRate c.density_entropy_derivative
  have he : rectIntegral c.Lx c.Ly (fun x y => c.rawRate t (x,y)) = c.entropyRate t := by
    unfold rectIntegral entropyRate
    apply integral_congr_ae
    filter_upwards [] with x
    exact c.rawRate_integral t x
  rw [he] at hh
  exact hh

/-- The entropy is C¹ in time for the smooth calculation. -/
theorem continuous_entropyRate (c : SmoothEntropyCurve) : Continuous c.entropyRate := by
  apply continuous_parametric_integral_of_continuous (μ := volume) (s := Icc 0 c.Lx) _ isCompact_Icc
  exact continuous_time_marginal (fun t z => c.pt t z*c.logratio t z)
    (c.cpt.mul c.continuous_logratio) c.Ly


theorem entropy_integration_by_parts (c : SmoothEntropyCurve)
    (ξ ξt : ℝ → ℝ) (a b : ℝ) (hξ : Continuous ξ) (hξt : Continuous ξt)
    (hdξ : ∀ t, HasDerivAt ξ (ξt t) t) (ha : ξ a = 0) (hb : ξ b = 0) :
    -(∫ t in a..b, c.entropy t*ξt t) = ∫ t in a..b, c.entropyRate t*ξ t := by
  have he : Continuous c.entropy := continuous_iff_continuousAt.mpr
    (fun t => (c.entropy_derivative t).continuousAt)
  have hi := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    he.continuousOn hξ.continuousOn (fun t _ => c.entropy_derivative t)
    (fun t _ => hdξ t) (c.continuous_entropyRate.intervalIntegrable a b)
    (hξt.intervalIntegrable a b)
  have h1 : IntervalIntegrable (fun t => c.entropyRate t*ξ t) volume a b :=
    (c.continuous_entropyRate.mul hξ).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun t => c.entropy t*ξt t) volume a b :=
    (he.mul hξt).intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2,ha,hb] at hi
  linarith

/-- Raccordement à l'opérateur LSV réel. La dépendance temporelle de V et des
coefficients reste arbitraire; seule la solution auxiliaire est différentiable. -/
theorem classical_entropy_inequality (c : SmoothEntropyCurve) (d : TorusLSVData) (t : ℝ)
    (hLx : d.Lx = c.Lx) (hLy : d.Ly = c.Ly)
    (hp : ∀ z, d.p z = c.p t z)
    (hpde : ∀ z, c.pt t z = d.operator z)
    (ρstar : ℝ) (hρ : ∀ z, |d.rho z| ≤ ρstar) (hρstar : ρstar < 1) :
    deriv c.entropy t+(1-ρstar)*d.dissipation/8 ≤
      (2*d.sourceH+d.sourceJ/2+d.sourceHx/2)/(1-ρstar) := by
  have he : c.entropyRate t = rectIntegral d.Lx d.Ly
      (fun x y => d.zeta (x,y)*d.operator (x,y)) := by
    have hq (x : ℝ) : d.q x = c.q t x := by
      dsimp [TorusLSVData.q,marginal,q]
      simp only [hLy,hp]
    unfold entropyRate
    rw [← hLx,← hLy]
    apply integral_congr_ae
    filter_upwards [] with x
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [TorusLSVData.zeta]
    rw [hq,hp,hpde]
    ring
  rw [(c.entropy_derivative t).deriv,he]
  exact d.centered_entropy_inequality ρstar hρ hρstar

end SmoothEntropyCurve
end
end LSV
