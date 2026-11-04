import LSV.ScalarSmoothedEquation
import LSV.LocalCompactLeibniz
import LSV.RectangleFlux

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

theorem smoothedDensity_deriv (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) :
    deriv (d.smoothedDensity K t)=d.smoothedDensity K.derivative t :=
  funext (fun x => (K.average_hasDerivAt d.hL (d.weakLaw t) x).deriv)

theorem smoothedFlux_periodic (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) :
    Function.Periodic (d.smoothedFlux K t) d.L := by
  intro x
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    dsimp only
    rw [K.circleTest_rep,K.circleTest_rep,show x+d.L-d.L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)=
      (x-d.L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))+d.L by ring,K.periodic])

def smoothedSquare (d : SmoothPeriodicScalarInput) (K : ScalarPeriodicKernel d.L)
    (t : ℝ) : ℝ := ∫ x in Icc 0 d.L, (d.smoothedDensity K t x)^2

theorem smoothedSquare_continuous (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) : Continuous (d.smoothedSquare K) :=
  continuous_parametric_integral_of_continuous
    ((d.smoothedDensity_joint_continuous K).pow 2) isCompact_Icc

theorem smoothedSquare_hasDerivAt_raw (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) (ht : t∈Ioo 0 d.T) :
    HasDerivAt (d.smoothedSquare K)
      (∫ x in Icc 0 d.L, d.smoothedDensity K t x*
        (d.smoothedFlux K.derivative.derivative t x+d.smoothedFlux K.derivative t x)) t := by
  let l := t/2
  let r := (t+d.T)/2
  have hl : l<t := by dsimp [l]; linarith [ht.1]
  have hr : t<r := by dsimp [r]; linarith [ht.2]
  have hmem : Icc l r⊆Ioo 0 d.T := by
    intro s hs
    dsimp [l,r] at hs
    constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
  apply hasDerivAt_integral_Icc_local
    (fun s x => (d.smoothedDensity K s x)^2)
    (fun s x => d.smoothedDensity K s x*
      (d.smoothedFlux K.derivative.derivative s x+d.smoothedFlux K.derivative s x))
    0 d.L l r t hl hr
  · exact (d.smoothedDensity_joint_continuous K).pow 2 |>.continuousOn
  · exact ((d.smoothedDensity_joint_continuous K).mul
      ((d.smoothedFlux_joint_continuous K.derivative.derivative).add
        (d.smoothedFlux_joint_continuous K.derivative))).continuousOn
  · intro s hs x _
    have hd := (d.smoothedDensity_hasDerivAt_time K s (hmem hs) x).pow 2
    rw [d.smoothedFlux_deriv,d.smoothedFlux_deriv] at hd
    convert hd using 1
    simp only [Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
    ring

/-- The square energy of the actual smoothed scalar law. The coefficient
is not moved outside convolution, and both integrations by parts are proved. -/
theorem smoothedSquare_hasDerivAt (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) (ht : t∈Ioo 0 d.T) :
    HasDerivAt (d.smoothedSquare K)
      (-(∫ x in Icc 0 d.L, d.smoothedDensity K.derivative t x*
        (d.smoothedFlux K.derivative t x+d.smoothedFlux K t x))) t := by
  have hc (J : ScalarPeriodicKernel d.L) := (d.smoothedFlux_smooth_space J t).continuous
  have hq := (d.smoothedDensity_smooth_space K t).continuous
  have hdq := (d.smoothedDensity_smooth_space K.derivative t).continuous
  have hi₁ := periodic_ibp_Icc (d.smoothedDensity K t) (d.smoothedDensity K.derivative t)
    (d.smoothedFlux K.derivative t) (d.smoothedFlux K.derivative.derivative t) d.L d.hL.le
    (K.average_periodic _) (d.smoothedFlux_periodic K.derivative t)
    (fun x => K.average_hasDerivAt d.hL _ x)
    (fun x => K.derivative.weightedAverage_hasDerivAt d.hL _ _ x) hdq (hc _)
  have hi₂ := periodic_ibp_Icc (d.smoothedDensity K t) (d.smoothedDensity K.derivative t)
    (d.smoothedFlux K t) (d.smoothedFlux K.derivative t) d.L d.hL.le
    (K.average_periodic _) (d.smoothedFlux_periodic K t)
    (fun x => K.average_hasDerivAt d.hL _ x)
    (fun x => K.weightedAverage_hasDerivAt d.hL _ _ x) hdq (hc _)
  have he : (∫ x in Icc 0 d.L, d.smoothedDensity K t x*
      (d.smoothedFlux K.derivative.derivative t x+d.smoothedFlux K.derivative t x))=
      -(∫ x in Icc 0 d.L, d.smoothedDensity K.derivative t x*
        (d.smoothedFlux K.derivative t x+d.smoothedFlux K t x)) := by
    simp_rw [mul_add]
    have hqi (J : ScalarPeriodicKernel d.L) : Integrable
        (fun x => d.smoothedDensity K t x*d.smoothedFlux J t x) (volume.restrict (Icc 0 d.L)) :=
      (hq.mul (hc J)).integrableOn_Icc
    have hdqi (J : ScalarPeriodicKernel d.L) : Integrable
        (fun x => d.smoothedDensity K.derivative t x*d.smoothedFlux J t x) (volume.restrict (Icc 0 d.L)) :=
      (hdq.mul (hc J)).integrableOn_Icc
    rw [integral_add (hqi _) (hqi _),integral_add (hdqi _) (hdqi _),hi₁,hi₂]
    ring
  exact he ▸ d.smoothedSquare_hasDerivAt_raw K t ht

/-- The first-order error used for parabolic energy. This differs from the
zeroth-order commutator: bounding its derivative is an additional obligation. -/
def smoothedFirstOrderError (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t x : ℝ) : ℝ :=
  d.smoothedFlux K.derivative t x-d.a (t,x)*d.smoothedDensity K.derivative t x+
    d.smoothedFlux K t x

theorem smoothedSquare_energy_inequality (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (amin t : ℝ) (hm : 0<amin)
    (ha : ∀ x, amin≤d.a (t,x)) (ht : t∈Ioo 0 d.T) :
    deriv (d.smoothedSquare K) t+
      (amin/2)*(∫ x in Icc 0 d.L, (d.smoothedDensity K.derivative t x)^2)≤
      (1/(2*amin))*(∫ x in Icc 0 d.L, (d.smoothedFirstOrderError K t x)^2) := by
  let u := d.smoothedDensity K.derivative t
  let A := d.smoothedFlux K.derivative t
  let B := d.smoothedFlux K t
  let E := d.smoothedFirstOrderError K t
  have hu : Continuous u := (d.smoothedDensity_smooth_space K.derivative t).continuous
  have hA : Continuous A := (d.smoothedFlux_smooth_space K.derivative t).continuous
  have hB : Continuous B := (d.smoothedFlux_smooth_space K t).continuous
  have he : Continuous E := (hA.sub ((d.smooth_a.continuous.comp
    (continuous_const.prodMk continuous_id)).mul hu)).add hB
  have hpoint (x : ℝ) : -(u x*(A x+B x))+(amin/2)*(u x)^2≤(1/(2*amin))*(E x)^2 := by
    have hE : E x=A x-d.a (t,x)*u x+B x := rfl
    have hpos := mul_nonneg (sub_nonneg.mpr (ha x)) (sq_nonneg (u x))
    rw [show (1/(2*amin))*(E x)^2=(E x)^2/(2*amin) by ring]
    apply (le_div_iff₀ (by positivity : 0<2*amin)).mpr
    have hs := sq_nonneg (amin*u x+E x)
    rw [show A x+B x=d.a (t,x)*u x+E x by linarith [hE]]
    nlinarith [mul_nonneg hm.le hpos]
  have hint := integral_mono_ae (μ := volume.restrict (Icc 0 d.L))
    (((hu.mul (hA.add hB)).neg.add (continuous_const.mul (hu.pow 2))).integrableOn_Icc)
    ((continuous_const.mul (he.pow 2)).integrableOn_Icc) (ae_of_all _ hpoint)
  simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply] at hint
  have h₁ : Integrable (fun x => -(u x*(A x+B x))) (volume.restrict (Icc 0 d.L)) :=
    (hu.mul (hA.add hB)).neg.integrableOn_Icc
  have h₂ : Integrable (fun x => (amin/2)*(u x)^2) (volume.restrict (Icc 0 d.L)) :=
    (continuous_const.mul (hu.pow 2)).integrableOn_Icc
  rw [integral_add h₁ h₂,integral_neg,
    integral_const_mul,integral_const_mul] at hint
  rw [(d.smoothedSquare_hasDerivAt K t ht).deriv]
  exact hint

/-- Integration of the exact energy identity includes time zero. Only interior
time derivatives are used; continuity supplies both endpoint traces. -/
theorem smoothedSquare_integrated_identity (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (t : ℝ) (ht : t∈Icc 0 d.T) :
    d.smoothedSquare K t-d.smoothedSquare K 0=
      ∫ s in 0..t, -(∫ x in Icc 0 d.L, d.smoothedDensity K.derivative s x*
        (d.smoothedFlux K.derivative s x+d.smoothedFlux K s x)) := by
  have hc : Continuous (fun s => -(∫ x in Icc 0 d.L, d.smoothedDensity K.derivative s x*
      (d.smoothedFlux K.derivative s x+d.smoothedFlux K s x))) :=
    (continuous_parametric_integral_of_continuous
      ((d.smoothedDensity_joint_continuous K.derivative).mul
        ((d.smoothedFlux_joint_continuous K.derivative).add
          (d.smoothedFlux_joint_continuous K))) isCompact_Icc).neg
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (d.smoothedSquare_continuous K).continuousOn
    (fun s hs => d.smoothedSquare_hasDerivAt K s ⟨hs.1,hs.2.trans_le ht.2⟩)
    (hc.intervalIntegrable 0 t)).symm

/-- Energy from the actual initial trace, with the first-order error retained.
A bound uniform in smoothing requires a separate estimate of this error. -/
theorem smoothedSquare_integrated_energy (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (amin t : ℝ) (hm : 0<amin)
    (ha : ∀ s∈Icc 0 d.T, ∀ x, amin≤d.a (s,x)) (ht : t∈Icc 0 d.T) :
    d.smoothedSquare K t+
      (amin/2)*(∫ s in 0..t, ∫ x in Icc 0 d.L, (d.smoothedDensity K.derivative s x)^2)≤
      d.smoothedSquare K 0+
      (1/(2*amin))*(∫ s in 0..t, ∫ x in Icc 0 d.L, (d.smoothedFirstOrderError K s x)^2) := by
  let R := fun s => -(∫ x in Icc 0 d.L, d.smoothedDensity K.derivative s x*
    (d.smoothedFlux K.derivative s x+d.smoothedFlux K s x))
  let G := fun s => ∫ x in Icc 0 d.L, (d.smoothedDensity K.derivative s x)^2
  let E := fun s => ∫ x in Icc 0 d.L, (d.smoothedFirstOrderError K s x)^2
  have hR : Continuous R := (continuous_parametric_integral_of_continuous
    ((d.smoothedDensity_joint_continuous K.derivative).mul
      ((d.smoothedFlux_joint_continuous K.derivative).add
        (d.smoothedFlux_joint_continuous K))) isCompact_Icc).neg
  have hG : Continuous G := continuous_parametric_integral_of_continuous
    ((d.smoothedDensity_joint_continuous K.derivative).pow 2) isCompact_Icc
  have hE : Continuous E := continuous_parametric_integral_of_continuous
    ((((d.smoothedFlux_joint_continuous K.derivative).sub
      (d.smooth_a.continuous.mul (d.smoothedDensity_joint_continuous K.derivative))).add
      (d.smoothedFlux_joint_continuous K)).pow 2) isCompact_Icc
  have hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), R s+(amin/2)*G s≤(1/(2*amin))*E s := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hst : s∈Ioo 0 d.T := ⟨hs.1,hs.2.trans_le ht.2⟩
    have hh := d.smoothedSquare_energy_inequality K amin s hm (ha s ⟨hst.1.le,hst.2.le⟩) hst
    rw [(d.smoothedSquare_hasDerivAt K s hst).deriv] at hh
    exact hh
  have hi := integral_mono_ae (μ := volume.restrict (Icc 0 t))
    ((hR.add (continuous_const.mul hG)).integrableOn_Icc)
    ((continuous_const.mul hE).integrableOn_Icc) hb
  simp only [Pi.add_apply,Pi.mul_apply] at hi
  have hRi : Integrable R (volume.restrict (Icc 0 t)) := hR.integrableOn_Icc
  have hGi : Integrable (fun s => (amin/2)*G s) (volume.restrict (Icc 0 t)) :=
    (continuous_const.mul hG).integrableOn_Icc
  rw [integral_add hRi hGi,integral_const_mul,integral_const_mul,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1] at hi
  have hid := d.smoothedSquare_integrated_identity K t ht
  change d.smoothedSquare K t-d.smoothedSquare K 0=∫ s in 0..t, R s at hid
  rw [← hid] at hi
  change d.smoothedSquare K t+(amin/2)*(∫ s in 0..t, G s)≤
    d.smoothedSquare K 0+(1/(2*amin))*(∫ s in 0..t, E s)
  linarith

end SmoothPeriodicScalarInput
end
end LSV
