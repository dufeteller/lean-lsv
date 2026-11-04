import LSV.PriceFlux

open scoped ContDiff

namespace LSV

noncomputable def partialX (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ F z (1,0)

noncomputable def partialY (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ F z (0,1)

theorem smooth_partialX (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (partialX F) := by
  exact (hF.fderiv_right (show (∞:ℕ∞ω)+1 ≤ ∞ by simp)).clm_apply contDiff_const

theorem smooth_partialY (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (partialY F) := by
  exact (hF.fderiv_right (show (∞:ℕ∞ω)+1 ≤ ∞ by simp)).clm_apply contDiff_const

theorem smooth_slice_derivative_x (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (x y : ℝ) :
    HasDerivAt (fun s => F (s,y)) (partialX F (x,y)) x := by
  exact ((hF.differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

theorem smooth_slice_derivative_y (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (x y : ℝ) :
    HasDerivAt (fun s => F (x,s)) (partialY F (x,y)) y := by
  exact ((hF.differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

/-- Raw entropy pairing from smooth periodic fields only. No derivative
formula, no integration-by-parts identity, and no boundary integral is an
input. For the book X,Y,C are its three divergence fluxes and z=log(p/q). -/
theorem smooth_divergence_entropy_pairing
    (z X Y C : ℝ × ℝ → ℝ) (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hz : ContDiff ℝ ∞ z) (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (hC : ContDiff ℝ ∞ C)
    (hpzx : ∀ y, Function.Periodic (fun x => z (x,y)) Lx)
    (hpzy : ∀ x, Function.Periodic (fun y => z (x,y)) Ly)
    (hpX : ∀ y, Function.Periodic (fun x => X (x,y)) Lx)
    (hpY : ∀ x, Function.Periodic (fun y => Y (x,y)) Ly)
    (hpC : ∀ y, Function.Periodic (fun x => C (x,y)) Lx) :
    rectIntegral Lx Ly (fun x y => z (x,y)*
      (partialX X (x,y)+partialY Y (x,y)+partialX C (x,y))) =
      -rectIntegral Lx Ly (fun x y => partialX z (x,y)*X (x,y)) -
      rectIntegral Lx Ly (fun x y => partialY z (x,y)*Y (x,y)) -
      rectIntegral Lx Ly (fun x y => partialX z (x,y)*C (x,y)) := by
  let d : PeriodicDivergenceData Lx Ly := {
    z := fun x y => z (x,y)
    zx := fun x y => partialX z (x,y)
    zy := fun x y => partialY z (x,y)
    X := fun x y => X (x,y)
    Xx := fun x y => partialX X (x,y)
    Y := fun x y => Y (x,y)
    Yy := fun x y => partialY Y (x,y)
    C := fun x y => C (x,y)
    Cx := fun x y => partialX C (x,y)
    hz := hz.continuous
    hzx := (smooth_partialX z hz).continuous
    hzy := (smooth_partialY z hz).continuous
    hX := hX.continuous
    hXx := (smooth_partialX X hX).continuous
    hY := hY.continuous
    hYy := (smooth_partialY Y hY).continuous
    hC := hC.continuous
    hCx := (smooth_partialX C hC).continuous
    pzx := hpzx
    pzy := hpzy
    pX := hpX
    pY := hpY
    pC := hpC
    dzx := smooth_slice_derivative_x z hz
    dzy := smooth_slice_derivative_y z hz
    dX := smooth_slice_derivative_x X hX
    dY := smooth_slice_derivative_y Y hY
    dC := smooth_slice_derivative_x C hC
  }
  exact divergence_entropy_pairing Lx Ly hLx hLy d

/-- Spatial differentiation of the book's conditional moment directly from
the primitive smooth p,V. Partial derivatives are computed by Lean's fderiv. -/
theorem conditional_log_moment_derivative_smooth
    (p V : ℝ × ℝ → ℝ) (L x₀ : ℝ) (hL : 0 < L)
    (hp : ContDiff ℝ ∞ p) (hV : ContDiff ℝ ∞ V)
    (hpp : ∀ z, 0 < p z) (hVp : ∀ z, 0 < V z) :
    HasDerivAt
      (fun x => Real.log ((∫ y in (0:ℝ)..L, V (x,y)*p (x,y)) /
        (∫ y in (0:ℝ)..L, p (x,y))))
      ((∫ y in (0:ℝ)..L,
        (V (x₀,y)*p (x₀,y)/(∫ z in (0:ℝ)..L, V (x₀,z)*p (x₀,z)))*
          (partialX p (x₀,y)/p (x₀,y)-
            (∫ z in (0:ℝ)..L, partialX p (x₀,z))/(∫ z in (0:ℝ)..L, p (x₀,z)))) +
       (∫ y in (0:ℝ)..L,
        (V (x₀,y)*p (x₀,y)/(∫ z in (0:ℝ)..L, V (x₀,z)*p (x₀,z)))*
          (partialX V (x₀,y)/V (x₀,y)))) x₀ := by
  exact conditional_log_moment_derivative
    (fun x y => p (x,y)) (fun x y => V (x,y))
    (fun x y => partialX p (x,y)) (fun x y => partialX V (x,y)) L x₀ hL
    hp.continuous hV.continuous (smooth_partialX p hp).continuous
    (smooth_partialX V hV).continuous
    (smooth_slice_derivative_x p hp) (smooth_slice_derivative_x V hV)
    (fun x y => hpp (x,y)) (fun x y => hVp (x,y))

/-- The factor flux formula directly from the book's primitive smooth slices.
No first or second derivative formulas are supplied as premises. -/
theorem factor_entropy_flux_smooth
    (p η b : ℝ → ℝ) (q L a : ℝ)
    (hp : ContDiff ℝ ∞ p) (hη : ContDiff ℝ ∞ η) (hb : ContDiff ℝ ∞ b)
    (hq : 0 < q) (hpp : ∀ y, 0 < p y) (hηp : ∀ y, 0 < η y)
    (hppd : Function.Periodic p L) (hηpd : Function.Periodic η L)
    (hbpd : Function.Periodic b L) :
    (∫ y in a..a+L, Real.log (p y/q)*
      (deriv (deriv (fun s => (η s)^2*p s)) y/2-
        deriv (fun s => b s*p s) y)) =
    (∫ y in a..a+L,
      -(1/2:ℝ)*p y*(η y*(deriv p y/p y))^2 +
        p y*η y*(deriv p y/p y)*(b y/η y-deriv η y)) := by
  let G := fun s => (η s)^2*p s
  let Gy := fun s => 2*η s*deriv η s*p s+(η s)^2*deriv p s
  have hd (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
      HasDerivAt f (deriv f x) x := (hf.differentiable (by simp) x).hasDerivAt
  have hG : ContDiff ℝ ∞ G := (hη.pow 2).mul hp
  have hGd : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.mp hG).2
  have hdG : ∀ y, HasDerivAt G (Gy y) y := by
    intro y
    convert ((hd η hη y).pow 2).mul (hd p hp y) using 1 <;> norm_num <;> ring
  have he : deriv G = Gy := funext (fun y => (hdG y).deriv)
  have hdd : ∀ y, HasDerivAt Gy (deriv (deriv G) y) y := by
    rw [← he]
    exact hd (deriv G) hGd
  have hi := factor_entropy_flux p (deriv p) η (deriv η) b (deriv b)
    (deriv (deriv G)) q L a hq hpp hηp hppd
    (derivative_periodic p (deriv p) L hppd (hd p hp)) hηpd
    (derivative_periodic η (deriv η) L hηpd (hd η hη)) hbpd
    (hd p hp) (hd η hη) (hd b hb) hdd
    (hp.continuous_deriv (by simp)) (hη.continuous_deriv (by simp))
    (hb.continuous_deriv (by simp)) (hGd.continuous_deriv (by simp))
  have hH : deriv (fun s => b s*p s) = fun y => deriv b y*p y+b y*deriv p y := by
    funext y
    exact ((hd b hb y).mul (hd p hp y)).deriv
  change (∫ y in a..a+L, Real.log (p y/q)*
    (deriv (deriv G) y/2-deriv (fun s => b s*p s) y)) = _
  rw [hH]
  exact hi

end LSV
