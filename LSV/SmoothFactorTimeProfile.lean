import LSV.ScalarGridSourceBounds

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- Directional spatial derivative on (time,(price,factor)) space. -/
def spatialTimeDerivative (F : ℝ × (ℝ × ℝ) → ℝ) (v : ℝ × ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ F w (0,v)

theorem smooth_spatialTimeDerivative (F : ℝ × (ℝ × ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (spatialTimeDerivative F v) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem spatialTimeDerivative_x_slice (F : ℝ × (ℝ × ℝ) → ℝ) (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (z : ℝ × ℝ) :
    spatialTimeDerivative F (1,0) (t,z)=partialX (fun w => F (t,w)) z := by
  have hslice : ContDiff ℝ ∞ (fun w : ℝ × ℝ => F (t,w)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hmap : HasDerivAt (fun s : ℝ => (t,(s,z.2))) (0,(1,0)) z.1 :=
    (hasDerivAt_const z.1 t).prodMk ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have hd := ((hF.differentiable (by simp) (t,z)).hasFDerivAt).comp_hasDerivAt z.1 hmap
  exact hd.unique (smooth_slice_derivative_x _ hslice z.1 z.2)

theorem spatialTimeDerivative_y_slice (F : ℝ × (ℝ × ℝ) → ℝ) (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (z : ℝ × ℝ) :
    spatialTimeDerivative F (0,1) (t,z)=partialY (fun w => F (t,w)) z := by
  have hslice : ContDiff ℝ ∞ (fun w : ℝ × ℝ => F (t,w)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hmap : HasDerivAt (fun s : ℝ => (t,(z.1,s))) (0,(0,1)) z.2 :=
    (hasDerivAt_const z.2 t).prodMk ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  have hd := ((hF.differentiable (by simp) (t,z)).hasFDerivAt).comp_hasDerivAt z.2 hmap
  exact hd.unique (smooth_slice_derivative_y _ hslice z.1 z.2)

namespace SmoothPeriodicScalarCurve

def timeV (g : SmoothPeriodicScalarCurve) (w : ℝ × (ℝ × ℝ)) := (g.coeff w.1).V w.2
def timeRho (g : SmoothPeriodicScalarCurve) (w : ℝ × (ℝ × ℝ)) := (g.coeff w.1).rho w.2
def timeEta (g : SmoothPeriodicScalarCurve) (w : ℝ × ℝ) := (g.coeff w.1).eta w.2
def timeDrift (g : SmoothPeriodicScalarCurve) (w : ℝ × ℝ) := (g.coeff w.1).b w.2

/-- Primitive joint smoothness for the auxiliary time-mollified torus
coefficients. It contains no joint density, source bound, entropy estimate,
or weak solution. This auxiliary profile must later be built by coefficient
mollification; it is not an added hypothesis on the original Borel model. -/
structure SmoothFactorTimeProfile (g : SmoothPeriodicScalarCurve) : Prop where
  V : ContDiff ℝ ∞ g.timeV
  rho : ContDiff ℝ ∞ g.timeRho
  eta : ContDiff ℝ ∞ g.timeEta
  drift : ContDiff ℝ ∞ g.timeDrift

def timeLogX (g : SmoothPeriodicScalarCurve) (w : ℝ × (ℝ × ℝ)) :=
  partialX (g.coeff w.1).V w.2/(g.coeff w.1).V w.2

def timeK (g : SmoothPeriodicScalarCurve) (w : ℝ × (ℝ × ℝ)) :=
  (g.coeff w.1).rho w.2*deriv (g.coeff w.1).eta w.2.2+
  (g.coeff w.1).eta w.2.2*partialY (g.coeff w.1).rho w.2+
  (g.coeff w.1).rho w.2*(g.coeff w.1).eta w.2.2/2*
    (partialY (g.coeff w.1).V w.2/(g.coeff w.1).V w.2)

def timeDriftRem (g : SmoothPeriodicScalarCurve) (w : ℝ × ℝ) :=
  (g.coeff w.1).b w.2/(g.coeff w.1).eta w.2-deriv (g.coeff w.1).eta w.2

theorem smooth_timeLogX (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ContDiff ℝ ∞ g.timeLogX := by
  have he : g.timeLogX=(fun w => spatialTimeDerivative g.timeV (1,0) w/g.timeV w) := by
    funext w
    rw [spatialTimeDerivative_x_slice _ hg.V]
    rfl
  rw [he]
  exact (smooth_spatialTimeDerivative _ hg.V _).div hg.V (fun w => ne_of_gt ((g.coeff w.1).pV w.2))

theorem smooth_timeDriftRem (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ContDiff ℝ ∞ g.timeDriftRem := by
  have he : g.timeDriftRem=(fun w => g.timeDrift w/g.timeEta w-partialY g.timeEta w) := by
    funext w
    rw [← (smooth_slice_derivative_y _ hg.eta w.1 w.2).deriv]
    rfl
  rw [he]
  exact (hg.drift.div hg.eta (fun w => ne_of_gt ((g.coeff w.1).peta w.2))).sub (smooth_partialY _ hg.eta)

theorem smooth_timeK (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ContDiff ℝ ∞ g.timeK := by
  let E : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun w => (w.1,w.2.2)
  have hE : ContDiff ℝ ∞ E := contDiff_fst.prodMk contDiff_snd.snd
  have he : g.timeK=(fun w => g.timeRho w*partialY g.timeEta (E w)+
      g.timeEta (E w)*spatialTimeDerivative g.timeRho (0,1) w+
      g.timeRho w*g.timeEta (E w)/2*(spatialTimeDerivative g.timeV (0,1) w/g.timeV w)) := by
    funext w
    rw [spatialTimeDerivative_y_slice _ hg.rho,spatialTimeDerivative_y_slice _ hg.V,
      ← (smooth_slice_derivative_y _ hg.eta w.1 w.2.2).deriv]
    rfl
  rw [he]
  exact ((hg.rho.mul ((smooth_partialY _ hg.eta).comp hE)).add
    ((hg.eta.comp hE).mul (smooth_spatialTimeDerivative _ hg.rho _))).add
    (((hg.rho.mul (hg.eta.comp hE)).div_const 2).mul
      ((smooth_spatialTimeDerivative _ hg.V _).div hg.V
        (fun w => ne_of_gt ((g.coeff w.1).pV w.2))))

/-- Source envelopes DERIVED by compactness from the primitive smooth
factor coefficients. No envelope for the unknown joint density occurs. -/
theorem time_factor_source_envelopes (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ CV CI CL CH : ℝ, 0 ≤ CV ∧ 0 ≤ CI ∧ 0 ≤ CL ∧ 0 ≤ CH ∧
      ∀ t ∈ Icc 0 g.T, ∀ z ∈ fundamentalRectangle g.initial.Lx g.initial.Ly,
        (g.coeff t).V z ≤ CV ∧ ((g.coeff t).V z)⁻¹ ≤ CI ∧
        |g.timeLogX (t,z)| ≤ CL ∧ (g.timeK (t,z))^2+(g.timeDriftRem (t,z.2))^2 ≤ CH := by
  let K : Set (ℝ × (ℝ × ℝ)) := Icc 0 g.T ×ˢ (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hVi : Continuous (fun w => (g.timeV w)⁻¹) :=
    hg.V.continuous.inv₀ (fun w => ne_of_gt ((g.coeff w.1).pV w.2))
  have hL := (g.smooth_timeLogX hg).continuous
  have hH : Continuous (fun w : ℝ × (ℝ × ℝ) => (g.timeK w)^2+(g.timeDriftRem (w.1,w.2.2))^2) :=
    ((g.smooth_timeK hg).continuous.pow 2).add
      (((g.smooth_timeDriftRem hg).continuous.comp (continuous_fst.prodMk continuous_snd.snd)).pow 2)
  obtain ⟨V,hV⟩ := hK.exists_bound_of_continuousOn hg.V.continuous.continuousOn
  obtain ⟨I,hI⟩ := hK.exists_bound_of_continuousOn hVi.continuousOn
  obtain ⟨L,hLL⟩ := hK.exists_bound_of_continuousOn hL.continuousOn
  obtain ⟨H,hHH⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  refine ⟨|V|,|I|,|L|,|H|,abs_nonneg _,abs_nonneg _,abs_nonneg _,abs_nonneg _,?_⟩
  intro t ht z hz
  have hw : (t,z) ∈ K := ⟨ht,hz⟩
  exact ⟨(le_abs_self _).trans ((hV (t,z) hw).trans (le_abs_self _)),
    (le_abs_self _).trans ((hI (t,z) hw).trans (le_abs_self _)),
    (hLL (t,z) hw).trans (le_abs_self _),
    (le_abs_self _).trans ((hHH (t,z) hw).trans (le_abs_self _))⟩
end SmoothPeriodicScalarCurve
end
end LSV
