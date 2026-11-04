import LSV.SmoothDivergence

open MeasureTheory Set
open scoped ContDiff

namespace LSV

noncomputable def marginal (L : ℝ) (F : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Icc 0 L, F (x,y)

theorem marginal_derivative (L : ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (x : ℝ) :
    HasDerivAt (marginal L F) (marginal L (partialX F) x) x := by
  exact hasDerivAt_integral_Icc (fun s y => F (s,y))
    (fun s y => partialX F (s,y)) 0 L x hF.continuous
    (smooth_partialX F hF).continuous (smooth_slice_derivative_x F hF)

/-- Smoothness of a conditional integral is a theorem, not LSV input data. -/
theorem smooth_marginal (L : ℝ) (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (marginal L F) := by
  have hall : ∀ n : ℕ, ∀ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G →
      ContDiff ℝ n (marginal L G) := by
    intro n
    induction n with
    | zero =>
      intro G hG
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        (fun x => (marginal_derivative L G hG x).continuousAt))
    | succ n ih =>
      intro G hG
      have hd : deriv (marginal L G) = marginal L (partialX G) :=
        funext (fun x => (marginal_derivative L G hG x).deriv)
      rw [show ((n+1:ℕ):ℕ∞ω) = (n:ℕ∞ω)+1 by simp, contDiff_succ_iff_deriv]
      refine ⟨fun x => (marginal_derivative L G hG x).differentiableAt, ?_, ?_⟩
      · simp
      · rw [hd]
        exact ih (partialX G) (smooth_partialX G hG)
  exact contDiff_infty.mpr (fun n => hall n F hF)

def PeriodicXY (F : ℝ × ℝ → ℝ) (Lx Ly : ℝ) : Prop :=
  (∀ y, Function.Periodic (fun x => F (x,y)) Lx) ∧
  (∀ x, Function.Periodic (fun y => F (x,y)) Ly)

theorem periodicXY_partialX (F : ℝ × ℝ → ℝ) (Lx Ly : ℝ)
    (hF : ContDiff ℝ ∞ F) (h : PeriodicXY F Lx Ly) :
    PeriodicXY (partialX F) Lx Ly := by
  constructor
  · intro y
    exact derivative_periodic _ _ Lx (h.1 y) (fun x => smooth_slice_derivative_x F hF x y)
  · intro x y
    change partialX F (x,y+Ly) = partialX F (x,y)
    have he : (fun s => F (s,y+Ly)) = (fun s => F (s,y)) :=
      funext (fun s => h.2 s y)
    rw [← (smooth_slice_derivative_x F hF x (y+Ly)).deriv,
      ← (smooth_slice_derivative_x F hF x y).deriv, he]

theorem periodicXY_partialY (F : ℝ × ℝ → ℝ) (Lx Ly : ℝ)
    (hF : ContDiff ℝ ∞ F) (h : PeriodicXY F Lx Ly) :
    PeriodicXY (partialY F) Lx Ly := by
  constructor
  · intro y x
    change partialY F (x+Lx,y) = partialY F (x,y)
    have he : (fun s => F (x+Lx,s)) = (fun s => F (x,s)) :=
      funext (fun s => h.1 s x)
    rw [← (smooth_slice_derivative_y F hF (x+Lx) y).deriv,
      ← (smooth_slice_derivative_y F hF x y).deriv, he]
  · intro x
    exact derivative_periodic _ _ Ly (h.2 x) (fun y => smooth_slice_derivative_y F hF x y)

theorem periodic_marginal (F : ℝ × ℝ → ℝ) (Lx Ly : ℝ)
    (h : ∀ y, Function.Periodic (fun x => F (x,y)) Lx) :
    Function.Periodic (marginal Ly F) Lx := by
  intro x
  unfold marginal
  apply integral_congr_ae
  filter_upwards [] with y
  exact h y x

/-- Only primitive fixed-time smooth torus data. No marginal, conditional
moment, score, derivative formula or integrated flux is supplied as a field.
The identity itself needs neither mass-one nor a correlation bound. -/
structure TorusLSVData where
  Lx : ℝ
  Ly : ℝ
  hLx : 0 < Lx
  hLy : 0 < Ly
  p : ℝ × ℝ → ℝ
  V : ℝ × ℝ → ℝ
  rho : ℝ × ℝ → ℝ
  a : ℝ → ℝ
  eta : ℝ → ℝ
  b : ℝ → ℝ
  sp : ContDiff ℝ ∞ p
  sV : ContDiff ℝ ∞ V
  srho : ContDiff ℝ ∞ rho
  sa : ContDiff ℝ ∞ a
  seta : ContDiff ℝ ∞ eta
  sb : ContDiff ℝ ∞ b
  pp : ∀ z, 0 < p z
  pV : ∀ z, 0 < V z
  pa : ∀ x, 0 < a x
  peta : ∀ y, 0 < eta y
  per_p : PeriodicXY p Lx Ly
  per_V : PeriodicXY V Lx Ly
  per_rho : PeriodicXY rho Lx Ly
  per_a : Function.Periodic a Lx
  per_eta : Function.Periodic eta Ly
  per_b : Function.Periodic b Ly

namespace PeriodicXY

theorem map {F : ℝ × ℝ → ℝ} {Lx Ly : ℝ} (h : PeriodicXY F Lx Ly)
    (g : ℝ → ℝ) : PeriodicXY (fun z => g (F z)) Lx Ly :=
  ⟨fun y x => congrArg g (h.1 y x), fun x y => congrArg g (h.2 x y)⟩

theorem map₂ {F G : ℝ × ℝ → ℝ} {Lx Ly : ℝ}
    (h : PeriodicXY F Lx Ly) (k : PeriodicXY G Lx Ly) (g : ℝ → ℝ → ℝ) :
    PeriodicXY (fun z => g (F z) (G z)) Lx Ly :=
  ⟨fun y x => congrArg₂ g (h.1 y x) (k.1 y x),
   fun x y => congrArg₂ g (h.2 x y) (k.2 x y)⟩

theorem mul {F G : ℝ × ℝ → ℝ} {Lx Ly : ℝ}
    (h : PeriodicXY F Lx Ly) (k : PeriodicXY G Lx Ly) :
    PeriodicXY (fun z => F z*G z) Lx Ly := h.map₂ k (·*·)

theorem div {F G : ℝ × ℝ → ℝ} {Lx Ly : ℝ}
    (h : PeriodicXY F Lx Ly) (k : PeriodicXY G Lx Ly) :
    PeriodicXY (fun z => F z/G z) Lx Ly := h.map₂ k (·/·)

theorem add {F G : ℝ × ℝ → ℝ} {Lx Ly : ℝ}
    (h : PeriodicXY F Lx Ly) (k : PeriodicXY G Lx Ly) :
    PeriodicXY (fun z => F z+G z) Lx Ly := h.map₂ k (·+·)

end PeriodicXY

noncomputable def liftX (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := f z.1
noncomputable def liftY (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := f z.2

theorem periodic_liftX (f : ℝ → ℝ) (Lx Ly : ℝ) (h : Function.Periodic f Lx) :
    PeriodicXY (liftX f) Lx Ly := ⟨fun _ => h, fun _ _ => rfl⟩

theorem periodic_liftY (f : ℝ → ℝ) (Lx Ly : ℝ) (h : Function.Periodic f Ly) :
    PeriodicXY (liftY f) Lx Ly := ⟨fun _ _ => rfl, fun _ => h⟩

namespace TorusLSVData

noncomputable section

def q (d : TorusLSVData) := marginal d.Ly d.p
def r (d : TorusLSVData) := marginal d.Ly (fun z => d.V z*d.p z)
def M (d : TorusLSVData) (x : ℝ) := d.r x/d.q x
def w (d : TorusLSVData) (z : ℝ × ℝ) := d.V z/d.M z.1
def zeta (d : TorusLSVData) (z : ℝ × ℝ) := Real.log (d.p z/d.q z.1)
def f (d : TorusLSVData) := partialX d.zeta
def g (d : TorusLSVData) := partialY d.zeta
def ellX (d : TorusLSVData) (z : ℝ × ℝ) := partialX d.V z/d.V z
def m (d : TorusLSVData) (x : ℝ) :=
  marginal d.Ly (fun z => d.w z*d.p z*d.f z) x/d.q x
def n (d : TorusLSVData) (x : ℝ) :=
  marginal d.Ly (fun z => d.w z*d.p z*d.ellX z) x/d.q x
def S (d : TorusLSVData) (x : ℝ) := deriv d.q x/d.q x
def aw (d : TorusLSVData) (z : ℝ × ℝ) := d.a z.1*d.w z
def P (d : TorusLSVData) (z : ℝ × ℝ) := d.aw z*d.p z
def H (d : TorusLSVData) (z : ℝ × ℝ) := (d.eta z.2)^2*d.p z
def J (d : TorusLSVData) (z : ℝ × ℝ) := d.b z.2*d.p z
def C0 (d : TorusLSVData) (z : ℝ × ℝ) :=
  d.rho z*d.eta z.2*Real.sqrt (d.aw z)*d.p z
def X (d : TorusLSVData) (z : ℝ × ℝ) := (partialX d.P z+d.P z)/2
def Y (d : TorusLSVData) (z : ℝ × ℝ) := partialY d.H z/2-d.J z
def C (d : TorusLSVData) := partialY d.C0
def operator (d : TorusLSVData) (z : ℝ × ℝ) :=
  partialX d.X z+partialY d.Y z+partialX d.C z
def A (d : TorusLSVData) (z : ℝ × ℝ) := Real.sqrt (d.aw z)*(d.f z-d.m z.1)
def B (d : TorusLSVData) (z : ℝ × ℝ) := d.eta z.2*d.g z
def k (d : TorusLSVData) (z : ℝ × ℝ) :=
  d.rho z*deriv d.eta z.2+d.eta z.2*partialY d.rho z+
    d.rho z*d.eta z.2/2*(partialY d.V z/d.V z)
def driftRem (d : TorusLSVData) (y : ℝ) := d.b y/d.eta y-deriv d.eta y
def coeff (d : TorusLSVData) (x : ℝ) := deriv d.a x+d.a x+d.a x*d.S x

theorem smooth_q (d : TorusLSVData) : ContDiff ℝ ∞ d.q := smooth_marginal _ _ d.sp
theorem smooth_r (d : TorusLSVData) : ContDiff ℝ ∞ d.r := smooth_marginal _ _ (d.sV.mul d.sp)

theorem q_pos (d : TorusLSVData) (x : ℝ) : 0 < d.q x := by
  have hi := positive_period_integral (fun y => d.p (x,y)) d.Ly d.hLy
    (d.sp.continuous.comp (continuous_const.prodMk continuous_id)) (fun y => d.pp (x,y))
  simpa only [q,marginal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_lt d.hLy)] using hi

theorem r_pos (d : TorusLSVData) (x : ℝ) : 0 < d.r x := by
  have hi := positive_period_integral (fun y => d.V (x,y)*d.p (x,y)) d.Ly d.hLy
    ((d.sV.mul d.sp).continuous.comp (continuous_const.prodMk continuous_id))
    (fun y => mul_pos (d.pV (x,y)) (d.pp (x,y)))
  simpa only [r,marginal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_lt d.hLy)] using hi

theorem M_pos (d : TorusLSVData) (x : ℝ) : 0 < d.M x := div_pos (d.r_pos x) (d.q_pos x)
theorem w_pos (d : TorusLSVData) (z : ℝ × ℝ) : 0 < d.w z := div_pos (d.pV z) (d.M_pos z.1)
theorem aw_pos (d : TorusLSVData) (z : ℝ × ℝ) : 0 < d.aw z := mul_pos (d.pa z.1) (d.w_pos z)
theorem smooth_M (d : TorusLSVData) : ContDiff ℝ ∞ d.M :=
  d.smooth_r.div d.smooth_q (fun x => ne_of_gt (d.q_pos x))
theorem smooth_w (d : TorusLSVData) : ContDiff ℝ ∞ d.w :=
  d.sV.div (d.smooth_M.comp contDiff_fst) (fun z => ne_of_gt (d.M_pos z.1))
theorem smooth_zeta (d : TorusLSVData) : ContDiff ℝ ∞ d.zeta :=
  (d.sp.div (d.smooth_q.comp contDiff_fst) (fun z => ne_of_gt (d.q_pos z.1))).log
    (fun z => ne_of_gt (div_pos (d.pp z) (d.q_pos z.1)))
theorem smooth_f (d : TorusLSVData) : ContDiff ℝ ∞ d.f := smooth_partialX _ d.smooth_zeta
theorem smooth_g (d : TorusLSVData) : ContDiff ℝ ∞ d.g := smooth_partialY _ d.smooth_zeta
theorem smooth_ellX (d : TorusLSVData) : ContDiff ℝ ∞ d.ellX :=
  (smooth_partialX _ d.sV).div d.sV (fun z => ne_of_gt (d.pV z))
theorem smooth_m (d : TorusLSVData) : ContDiff ℝ ∞ d.m :=
  (smooth_marginal _ _ ((d.smooth_w.mul d.sp).mul d.smooth_f)).div d.smooth_q
    (fun x => ne_of_gt (d.q_pos x))
theorem smooth_n (d : TorusLSVData) : ContDiff ℝ ∞ d.n :=
  (smooth_marginal _ _ ((d.smooth_w.mul d.sp).mul d.smooth_ellX)).div d.smooth_q
    (fun x => ne_of_gt (d.q_pos x))
theorem smooth_aw (d : TorusLSVData) : ContDiff ℝ ∞ d.aw := (d.sa.comp contDiff_fst).mul d.smooth_w
theorem smooth_P (d : TorusLSVData) : ContDiff ℝ ∞ d.P := d.smooth_aw.mul d.sp
theorem smooth_H (d : TorusLSVData) : ContDiff ℝ ∞ d.H := ((d.seta.comp contDiff_snd).pow 2).mul d.sp
theorem smooth_J (d : TorusLSVData) : ContDiff ℝ ∞ d.J := (d.sb.comp contDiff_snd).mul d.sp
theorem smooth_C0 (d : TorusLSVData) : ContDiff ℝ ∞ d.C0 :=
  (((d.srho.mul (d.seta.comp contDiff_snd)).mul
    (d.smooth_aw.sqrt (fun z => ne_of_gt (d.aw_pos z)))).mul d.sp)
theorem smooth_X (d : TorusLSVData) : ContDiff ℝ ∞ d.X :=
  ((smooth_partialX _ d.smooth_P).add d.smooth_P).div_const 2
theorem smooth_Y (d : TorusLSVData) : ContDiff ℝ ∞ d.Y :=
  ((smooth_partialY _ d.smooth_H).div_const 2).sub d.smooth_J
theorem smooth_C (d : TorusLSVData) : ContDiff ℝ ∞ d.C := smooth_partialY _ d.smooth_C0

theorem per_q (d : TorusLSVData) : Function.Periodic d.q d.Lx := periodic_marginal _ _ _ d.per_p.1
theorem per_r (d : TorusLSVData) : Function.Periodic d.r d.Lx :=
  periodic_marginal _ _ _ (d.per_V.mul d.per_p).1
theorem per_M (d : TorusLSVData) : Function.Periodic d.M d.Lx := by
  intro x; dsimp [M]; rw [d.per_r x,d.per_q x]
theorem per_w (d : TorusLSVData) : PeriodicXY d.w d.Lx d.Ly :=
  d.per_V.div (periodic_liftX _ _ _ d.per_M)
theorem per_zeta (d : TorusLSVData) : PeriodicXY d.zeta d.Lx d.Ly :=
  (d.per_p.div (periodic_liftX _ _ _ d.per_q)).map Real.log
theorem per_aw (d : TorusLSVData) : PeriodicXY d.aw d.Lx d.Ly :=
  (periodic_liftX _ _ _ d.per_a).mul d.per_w
theorem per_P (d : TorusLSVData) : PeriodicXY d.P d.Lx d.Ly := d.per_aw.mul d.per_p
theorem per_H (d : TorusLSVData) : PeriodicXY d.H d.Lx d.Ly :=
  ((periodic_liftY _ _ _ d.per_eta).map (fun x => x^2)).mul d.per_p
theorem per_J (d : TorusLSVData) : PeriodicXY d.J d.Lx d.Ly :=
  (periodic_liftY _ _ _ d.per_b).mul d.per_p
theorem per_C0 (d : TorusLSVData) : PeriodicXY d.C0 d.Lx d.Ly :=
  ((d.per_rho.mul (periodic_liftY _ _ _ d.per_eta)).mul (d.per_aw.map Real.sqrt)).mul d.per_p
theorem per_X (d : TorusLSVData) : PeriodicXY d.X d.Lx d.Ly :=
  ((periodicXY_partialX _ _ _ d.smooth_P d.per_P).add d.per_P).map (·/2)
theorem per_Y (d : TorusLSVData) : PeriodicXY d.Y d.Lx d.Ly :=
  ((periodicXY_partialY _ _ _ d.smooth_H d.per_H).map (·/2)).map₂ d.per_J (·-·)
theorem per_C (d : TorusLSVData) : PeriodicXY d.C d.Lx d.Ly :=
  periodicXY_partialY _ _ _ d.smooth_C0 d.per_C0

end
end TorusLSVData

end LSV
