import LSV.FinitePeriodicGrid

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- Scalar forward kernel on (time, price) coordinates. -/
def scalarFluxKernel (F : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  (partialY (partialY F) w+partialY F w)/2

def timeSliceIntegral (l r : ℝ) (F : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Icc l r, F (t,x)

/-- Smoothness of an integral over an arbitrary compact interval, with no
regularity of that integral supplied as a hypothesis. -/
theorem smooth_parameterIntegral_Icc (l r : ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fun x => ∫ y in Icc l r, F (x,y)) := by
  have hd (G : ℝ × ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (x : ℝ) :
      HasDerivAt (fun t => ∫ y in Icc l r, G (t,y)) (∫ y in Icc l r, partialX G (x,y)) x :=
    hasDerivAt_integral_Icc (fun t y => G (t,y)) (fun t y => partialX G (t,y)) l r x
      hG.continuous (smooth_partialX _ hG).continuous (smooth_slice_derivative_x _ hG)
  have hall : ∀ n : ℕ, ∀ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G →
      ContDiff ℝ n (fun x => ∫ y in Icc l r, G (x,y)) := by
    intro n
    induction n with
    | zero =>
      intro G hG
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun x => (hd G hG x).continuousAt))
    | succ n ih =>
      intro G hG
      rw [show ((n+1 : ℕ) : ℕ∞ω)=(n : ℕ∞ω)+1 by simp,contDiff_succ_iff_deriv]
      refine ⟨fun x => (hd G hG x).differentiableAt,by simp,?_⟩
      have he : deriv (fun x => ∫ y in Icc l r, G (x,y)) =
          (fun x => ∫ y in Icc l r, partialX G (x,y)) := funext (fun x => (hd G hG x).deriv)
      rw [he]
      exact ih _ (smooth_partialX _ hG)
  exact contDiff_infty.mpr (fun n => hall n F hF)

theorem timeSliceIntegral_smooth (l r : ℝ) (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (timeSliceIntegral l r F) :=
  smooth_parameterIntegral_Icc l r (fun w => F (w.2,w.1))
    (hF.comp (contDiff_snd.prodMk contDiff_fst))

theorem timeSliceIntegral_derivative (l r : ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (x : ℝ) :
    HasDerivAt (timeSliceIntegral l r F) (timeSliceIntegral l r (partialY F) x) x :=
  hasDerivAt_integral_Icc (fun x t => F (t,x)) (fun x t => partialY F (t,x)) l r x
    (hF.continuous.comp (continuous_snd.prodMk continuous_fst))
    ((smooth_partialY _ hF).continuous.comp (continuous_snd.prodMk continuous_fst))
    (fun x t => smooth_slice_derivative_y F hF t x)

theorem scalarFluxKernel_smooth (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (scalarFluxKernel F) :=
  ((smooth_partialY _ (smooth_partialY _ hF)).add (smooth_partialY _ hF)).div_const 2

/-- The divergence-form forward operator really equals the second-order
kernel for a smooth scalar flux; the identity is not an operator premise. -/
theorem scalarForward_from_flux (a q : ℝ → ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (t : ℝ)
    (hprod : (fun x => a x*q x)=(fun x => F (t,x))) (x : ℝ) :
    scalarForward a q x=scalarFluxKernel F (t,x) := by
  have hd : deriv (fun x => F (t,x))=(fun x => partialY F (t,x)) :=
    funext (fun x => (smooth_slice_derivative_y _ hF t x).deriv)
  unfold scalarForward
  simp_rw [show ∀ s, a s*q s=F (t,s) from fun s => congrFun hprod s]
  rw [hd]
  exact (((smooth_slice_derivative_y _ (smooth_partialY _ hF) t x).add
    (smooth_slice_derivative_y _ hF t x)).div_const 2).deriv

/-- Price differentiation commutes twice with the actual compact time
integral. This supplies exact scalar closure for the averaged coefficient. -/
theorem scalarForward_timeSliceIntegral (l r tau : ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (a q : ℝ → ℝ)
    (hprod : (fun x => a x*q x)=(fun x => timeSliceIntegral l r F x/tau)) (x : ℝ) :
    scalarForward a q x=timeSliceIntegral l r (scalarFluxKernel F) x/tau := by
  have hD : deriv (fun x => timeSliceIntegral l r F x/tau) =
      (fun x => timeSliceIntegral l r (partialY F) x/tau) :=
    funext (fun x => ((timeSliceIntegral_derivative l r F hF x).div_const tau).deriv)
  have hd := (((timeSliceIntegral_derivative l r (partialY F) (smooth_partialY _ hF) x).div_const tau).add
    ((timeSliceIntegral_derivative l r F hF x).div_const tau)).div_const 2
  unfold scalarForward
  simp_rw [show ∀ s, a s*q s=timeSliceIntegral l r F s/tau from fun s => congrFun hprod s]
  rw [hD]
  have hdEq := hd.deriv
  simp only [Pi.add_apply] at hdEq
  rw [hdEq]
  have hI1 : Integrable (fun t => partialY (partialY F) (t,x)) (volume.restrict (Icc l r)) :=
    ((smooth_partialY _ (smooth_partialY _ hF)).continuous.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc
  have hI2 : Integrable (fun t => partialY F (t,x)) (volume.restrict (Icc l r)) :=
    ((smooth_partialY _ hF).continuous.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc
  have he : timeSliceIntegral l r (scalarFluxKernel F) x =
      (timeSliceIntegral l r (partialY (partialY F)) x+timeSliceIntegral l r (partialY F) x)/2 := by
    dsimp [timeSliceIntegral,scalarFluxKernel]
    rw [integral_div,integral_add hI1 hI2]
  rw [he]
  ring

/-- The exact time-averaged price coefficient, using its endpoint marginal. -/
def averagedPrice (l r : ℝ) (a q : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  timeSliceIntegral l r (fun w => a w*q w) x/((r-l)*q (r,x))

theorem averagedPrice_flux (l r : ℝ) (a q : ℝ × ℝ → ℝ)
    (hq : ∀ x, 0 < q (r,x)) :
    (fun x => averagedPrice l r a q x*q (r,x)) =
      (fun x => timeSliceIntegral l r (fun w => a w*q w) x/(r-l)) := by
  funext x
  unfold averagedPrice
  field_simp [ne_of_gt (hq x)]

theorem averagedPrice_smooth (l r : ℝ) (hlr : l < r) (a q : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) (hqp : ∀ x, 0 < q (r,x)) :
    ContDiff ℝ ∞ (averagedPrice l r a q) :=
  (timeSliceIntegral_smooth l r _ (ha.mul hq)).div
    (contDiff_const.mul (hq.comp (contDiff_const.prodMk contDiff_id)))
    (fun x => mul_ne_zero (ne_of_gt (sub_pos.mpr hlr)) (ne_of_gt (hqp x)))

theorem averagedPrice_periodic (l r L : ℝ) (a q : ℝ × ℝ → ℝ)
    (ha : ∀ t, Function.Periodic (fun x => a (t,x)) L)
    (hq : ∀ t, Function.Periodic (fun x => q (t,x)) L) :
    Function.Periodic (averagedPrice l r a q) L := by
  intro x
  unfold averagedPrice timeSliceIntegral
  rw [show q (r,x+L)=q (r,x) from hq r x]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by
    change a (t,x+L)*q (t,x+L)=a (t,x)*q (t,x)
    rw [show a (t,x+L)=a (t,x) from ha t x,show q (t,x+L)=q (t,x) from hq t x])

theorem averagedPrice_positive (l r : ℝ) (hlr : l < r) (a q : ℝ × ℝ → ℝ)
    (ha : Continuous a) (hq : Continuous q)
    (hap : ∀ t ∈ Icc l r, ∀ x, 0 < a (t,x))
    (hqp : ∀ t ∈ Icc l r, ∀ x, 0 < q (t,x)) (x : ℝ) :
    0 < averagedPrice l r a q x := by
  have hF : Continuous (fun t => a (t,x)*q (t,x)) :=
    (ha.mul hq).comp (continuous_id.prodMk continuous_const)
  have hi : 0 < ∫ t in l..r, a (t,x)*q (t,x) :=
    intervalIntegral.integral_pos hlr hF.continuousOn
      (fun t ht => (mul_pos (hap t ⟨ht.1.le,ht.2⟩ x) (hqp t ⟨ht.1.le,ht.2⟩ x)).le)
      ⟨l,⟨le_rfl,hlr.le⟩,mul_pos (hap l ⟨le_rfl,hlr.le⟩ x) (hqp l ⟨le_rfl,hlr.le⟩ x)⟩
  change 0 < (∫ t in Icc l r, a (t,x)*q (t,x))/((r-l)*q (r,x))
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlr.le]
  exact div_pos hi (mul_pos (sub_pos.mpr hlr) (hqp r ⟨hlr.le,le_rfl⟩ x))

/-- Exact discrete marginal identity from the independent scalar PDE.
The forward equation is supplied only for q, not for any joint density. -/
theorem averagedPrice_exact_scalar_step (l r : ℝ) (hlr : l < r) (a q : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
    (hqp : ∀ x, 0 < q (r,x))
    (hPDE : ∀ t ∈ Icc l r, ∀ x, partialX q (t,x)=scalarFluxKernel (fun w => a w*q w) (t,x)) (x : ℝ) :
    (q (r,x)-q (l,x))/(r-l)=scalarForward (averagedPrice l r a q) (fun x => q (r,x)) x := by
  have hflux := scalarForward_timeSliceIntegral l r (r-l) (fun w => a w*q w) (ha.mul hq)
    (averagedPrice l r a q) (fun x => q (r,x)) (averagedPrice_flux l r a q hqp) x
  have hi : (∫ t in l..r, scalarFluxKernel (fun w => a w*q w) (t,x))=q (r,x)-q (l,x) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      have htI : t ∈ Icc l r := by simpa only [uIcc_of_le hlr.le] using ht
      rw [← hPDE t htI x]
      exact smooth_slice_derivative_x _ hq t x
    · exact ((scalarFluxKernel_smooth _ (ha.mul hq)).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable l r
  rw [intervalIntegral.integral_of_le hlr.le,← integral_Icc_eq_integral_Ioc] at hi
  rw [hflux]
  dsimp [timeSliceIntegral]
  rw [hi]

/-- The scalar flux has zero integral on one spatial period, by FTC and
periodicity of its actual first derivative. -/
theorem scalarFluxKernel_integral_zero (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (L : ℝ) (hL : 0 < L) (t : ℝ)
    (hper : Function.Periodic (fun x => F (t,x)) L) :
    (∫ x in Icc 0 L, scalarFluxKernel F (t,x))=0 := by
  have hdper := derivative_periodic (fun x => F (t,x)) (fun x => partialY F (t,x))
    L hper (fun x => smooth_slice_derivative_y _ hF t x)
  have hj : Function.Periodic (fun x => (partialY F (t,x)+F (t,x))/2) L := by
    intro x
    change (partialY F (t,x+L)+F (t,x+L))/2=(partialY F (t,x)+F (t,x))/2
    rw [show partialY F (t,x+L)=partialY F (t,x) from hdper x,
      show F (t,x+L)=F (t,x) from hper x]
  have hd (x : ℝ) : HasDerivAt (fun x => (partialY F (t,x)+F (t,x))/2)
      (scalarFluxKernel F (t,x)) x := by
    simpa only [Pi.add_apply,scalarFluxKernel] using
      (((smooth_slice_derivative_y _ (smooth_partialY _ hF) t x).add
        (smooth_slice_derivative_y _ hF t x)).div_const 2)
  have hh := integral_periodic_derivative _ _ L 0 hj hd
    ((scalarFluxKernel_smooth _ hF).continuous.comp (continuous_const.prodMk continuous_id))
  rw [zero_add,intervalIntegral.integral_of_le hL.le,← integral_Icc_eq_integral_Ioc] at hh
  exact hh

/-- Probability mass is conserved by the independent smooth scalar PDE;
it is not a separately assumed grid invariant. -/
theorem scalar_pde_preserves_mass (l r L : ℝ) (hlr : l ≤ r) (hL : 0 < L)
    (q F : ℝ × ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ t, Function.Periodic (fun x => F (t,x)) L)
    (hPDE : ∀ t ∈ Icc l r, ∀ x, partialX q (t,x)=scalarFluxKernel F (t,x)) :
    (∫ x in Icc 0 L, q (r,x))=(∫ x in Icc 0 L, q (l,x)) := by
  have hd (t : ℝ) (ht : t ∈ uIcc l r) :
      HasDerivAt (fun t => ∫ x in Icc 0 L, q (t,x)) 0 t := by
    have htI : t ∈ Icc l r := by simpa only [uIcc_of_le hlr] using ht
    have hh := hasDerivAt_integral_Icc (fun t x => q (t,x))
      (fun t x => partialX q (t,x)) 0 L t hq.continuous
      (smooth_partialX _ hq).continuous (smooth_slice_derivative_x _ hq)
    have hz : (∫ x in Icc 0 L, partialX q (t,x))=0 := by
      calc
        _ = ∫ x in Icc 0 L, scalarFluxKernel F (t,x) :=
          integral_congr_ae (ae_of_all _ (fun x => hPDE t htI x))
        _ = 0 := scalarFluxKernel_integral_zero F hF L hL t (hper t)
    simpa only [hz] using hh
  have hFTC : (∫ t in l..r, (0 : ℝ))=
      (∫ x in Icc 0 L, q (r,x))-(∫ x in Icc 0 L, q (l,x)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    exact continuous_const.intervalIntegrable l r
  have hz : (∫ x in Icc 0 L, q (r,x))-(∫ x in Icc 0 L, q (l,x))=0 := by
    simpa using hFTC.symm
  exact sub_eq_zero.mp hz
end
end LSV
