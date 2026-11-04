import LSV.ScalarConstructedEvolution
import LSV.PeriodicGaussianKernel

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A spatial smoothing kernel; positivity and mass are separate properties.
The derivative kernels belong to the same type. -/
structure ScalarPeriodicKernel (L : ℝ) where
  value : ℝ → ℝ
  smooth : ContDiff ℝ ∞ value
  periodic : Function.Periodic value L

namespace ScalarPeriodicKernel
variable {L : ℝ}

def derivative (K : ScalarPeriodicKernel L) : ScalarPeriodicKernel L where
  value := deriv K.value
  smooth := (contDiff_infty_iff_deriv.mp K.smooth).2
  periodic := by
    intro x
    have hh := (K.smooth.differentiable (by simp) (x+L)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const L)
    have he : (fun y => K.value (y+L))=K.value := funext K.periodic
    simp only [Function.comp_def,mul_one,id_eq] at hh
    rw [he] at hh
    exact hh.unique (K.smooth.differentiable (by simp) x).hasDerivAt

theorem bounded (K : ScalarPeriodicKernel L) (hL : 0<L) :
    ∃ C : ℝ, 0≤C ∧ ∀ y, |K.value y|≤C := by
  obtain ⟨C,hC,hb⟩ := continuous_periodic_global_bound L L hL hL
    (fun z : ℝ × ℝ => K.value z.1) (K.smooth.continuous.comp continuous_fst)
    ⟨fun _ => K.periodic,fun _ _ => rfl⟩
  exact ⟨C,hC,fun y => hb (y,0)⟩

def reflected (K : ScalarPeriodicKernel L) (x : ℝ) : ℝ → ℝ :=
  fun y => K.value (x-y)

theorem reflected_smooth (K : ScalarPeriodicKernel L) (x : ℝ) :
    ContDiff ℝ ∞ (K.reflected x) := K.smooth.comp (contDiff_const.sub contDiff_id)

theorem reflected_periodic (K : ScalarPeriodicKernel L) (x : ℝ) :
    Function.Periodic (K.reflected x) L := by
  intro y
  change K.value (x-(y+L))=K.value (x-y)
  rw [show x-(y+L)=(x-y)-L by ring]
  exact K.periodic.sub_eq (x-y)

theorem reflected_deriv (K : ScalarPeriodicKernel L) (x : ℝ) :
    deriv (K.reflected x)=fun y => -K.derivative.value (x-y) := by
  funext y
  have hh := (K.smooth.differentiable (by simp) (x-y)).hasDerivAt.comp y
    ((hasDerivAt_id y).const_sub x)
  simp only [Function.comp_def,mul_neg_one] at hh
  exact hh.deriv

theorem reflected_deriv_two (K : ScalarPeriodicKernel L) (x : ℝ) :
    deriv (deriv (K.reflected x))=fun y => K.derivative.derivative.value (x-y) := by
  rw [K.reflected_deriv]
  funext y
  have hh := ((K.derivative.smooth.differentiable (by simp) (x-y)).hasDerivAt.comp y
    ((hasDerivAt_id y).const_sub x)).neg
  simp only [Function.comp_def,mul_neg_one,neg_neg] at hh
  exact hh.deriv

private theorem normalized_periodic (K : ScalarPeriodicKernel L) (x : ℝ) :
    Function.Periodic (fun y => K.reflected x (L*y)) 1 := by
  intro y
  change K.reflected x (L*(y+1))=K.reflected x (L*y)
  rw [mul_add,mul_one]
  exact K.reflected_periodic x (L*y)

/-- Reflected kernel as an actual continuous test on the normalized circle. -/
def circleTest (K : ScalarPeriodicKernel L) (x : ℝ) : C(UnitAddCircle,ℝ) :=
  ⟨(K.normalized_periodic x).lift,by
    apply QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
    exact (K.reflected_smooth x).continuous.comp (continuous_const.mul continuous_id)⟩

theorem circleTest_coe (K : ScalarPeriodicKernel L) (hL : 0<L) (x y : ℝ) :
    K.circleTest x ((y/L : ℝ) : UnitAddCircle)=K.value (x-y) := by
  change K.value (x-L*(y/L))=_
  rw [mul_div_cancel₀ y hL.ne']

theorem circleTest_rep (K : ScalarPeriodicKernel L) (x : ℝ) (z : UnitAddCircle) :
    K.circleTest x z=K.value (x-L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)) := by
  conv_lhs => rw [← AddCircle.coe_equivIco (p := (1:ℝ)) (a := 0) (y := z)]
  rfl

theorem circleTest_smooth (K : ScalarPeriodicKernel L) (hL : 0<L) (x : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ => K.circleTest x ((y/L : ℝ) : UnitAddCircle)) := by
  simp_rw [K.circleTest_coe hL]
  exact K.reflected_smooth x

theorem circleTest_joint_continuous (K : ScalarPeriodicKernel L) :
    Continuous (fun w : ℝ × UnitAddCircle => K.circleTest w.1 w.2) := by
  have hq : IsOpenQuotientMap (fun y : ℝ => (y : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  apply (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.mp
  exact K.smooth.continuous.comp (continuous_fst.sub (continuous_const.mul continuous_snd))

def average (K : ScalarPeriodicKernel L) (μ : ProbabilityMeasure UnitAddCircle) (x : ℝ) : ℝ :=
  ∫ z, K.circleTest x z ∂(μ : Measure UnitAddCircle)

theorem average_hasDerivAt (K : ScalarPeriodicKernel L) (hL : 0<L)
    (μ : ProbabilityMeasure UnitAddCircle) (x : ℝ) :
    HasDerivAt (K.average μ) (K.derivative.average μ x) x := by
  obtain ⟨C,_,hC⟩ := K.derivative.bounded hL
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x z => K.circleTest x z) (F' := fun x z => K.derivative.circleTest x z)
    (μ := (μ : Measure UnitAddCircle)) (bound := fun _ => C)
    (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall (fun u => (K.circleTest u).continuous.aestronglyMeasurable))
    ((K.circleTest x).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (K.derivative.circleTest x).continuous.aestronglyMeasurable
    (ae_of_all _ (fun z u _ => by
      simpa [K.derivative.circleTest_rep,Real.norm_eq_abs] using hC (u-L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))))
    (integrable_const C) ?_).2
  exact ae_of_all _ (fun z u _ => by
    simp_rw [K.circleTest_rep,K.derivative.circleTest_rep]
    simpa only [derivative,Function.comp_def,mul_one,id_eq] using!
      (K.smooth.differentiable (by simp) (u-L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))).hasDerivAt.comp u
        ((hasDerivAt_id u).sub_const (L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))))

theorem average_smooth (K : ScalarPeriodicKernel L) (hL : 0<L)
    (μ : ProbabilityMeasure UnitAddCircle) : ContDiff ℝ ∞ (K.average μ) := by
  have hh (n : ℕ) : ∀ J : ScalarPeriodicKernel L, ContDiff ℝ n (J.average μ) := by
    induction n with
    | zero =>
      intro J
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        (fun x => (J.average_hasDerivAt hL μ x).continuousAt))
    | succ n ih =>
      intro J
      rw [show ((n+1:ℕ):ℕ∞ω)=(n:ℕ∞ω)+1 by simp,contDiff_succ_iff_deriv]
      refine ⟨fun x => (J.average_hasDerivAt hL μ x).differentiableAt,?_,?_⟩
      · simp
      · rw [show deriv (J.average μ)=J.derivative.average μ from
          funext (fun x => (J.average_hasDerivAt hL μ x).deriv)]
        exact ih J.derivative
  exact contDiff_infty.mpr (fun n => hh n K)

theorem average_periodic (K : ScalarPeriodicKernel L) (μ : ProbabilityMeasure UnitAddCircle) :
    Function.Periodic (K.average μ) L := by
  intro x
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    rw [K.circleTest_rep,K.circleTest_rep,show x+L-L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)=
      (x-L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))+L by ring,K.periodic])

theorem average_positive (K : ScalarPeriodicKernel L) (hp : ∀ y, 0<K.value y)
    (μ : ProbabilityMeasure UnitAddCircle) (x : ℝ) : 0<K.average μ x := by
  have hpos (z : UnitAddCircle) : 0<K.circleTest x z := by
    rw [K.circleTest_rep]; exact hp _
  apply (integral_pos_iff_support_of_nonneg (fun z => (hpos z).le)
    ((K.circleTest x).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
  have hs : Function.support (fun z => K.circleTest x z)=univ := by
    ext z; exact iff_of_true (hpos z).ne' (mem_univ z)
  simp [hs]

/-- Mass preservation needs the actual shifted kernel integrals. -/
theorem average_mass (K : ScalarPeriodicKernel L) (hL : 0<L)
    (hm : ∀ c, (∫ x in Icc 0 L, K.value (x-c))=1)
    (μ : ProbabilityMeasure UnitAddCircle) : (∫ x in Icc 0 L, K.average μ x)=1 := by
  obtain ⟨C,_,hC⟩ := K.bounded hL
  have hi : Integrable (fun w : ℝ × UnitAddCircle => K.circleTest w.1 w.2)
      ((volume.restrict (Icc 0 L)).prod (μ : Measure UnitAddCircle)) := by
    apply (integrable_const C).mono' K.circleTest_joint_continuous.aestronglyMeasurable
    exact ae_of_all _ (fun w => by simpa only [K.circleTest_rep,Real.norm_eq_abs] using hC _)
  unfold average
  rw [integral_integral_swap hi]
  simp_rw [K.circleTest_rep,hm]
  simp

/-- For a fixed continuous test, averaging along the already constructed
probability curve is continuous in time. -/
theorem average_time_continuous (K : ScalarPeriodicKernel L)
    (ν : ℝ → ProbabilityMeasure UnitAddCircle) (hν : Continuous ν) (x : ℝ) :
    Continuous (fun t => K.average (ν t) x) :=
  (ProbabilityMeasure.continuous_integral_continuousMap (K.circleTest x)).comp hν

/-- Used for the smoothed forward flux. The continuous weight depends on
the integration coordinate, not on the spatial differentiation parameter. -/
def weightedAverage (K : ScalarPeriodicKernel L) (μ : ProbabilityMeasure UnitAddCircle)
    (w : C(UnitAddCircle,ℝ)) (x : ℝ) : ℝ :=
  ∫ z, w z*K.circleTest x z ∂(μ : Measure UnitAddCircle)

theorem weightedAverage_hasDerivAt (K : ScalarPeriodicKernel L) (hL : 0<L)
    (μ : ProbabilityMeasure UnitAddCircle) (w : C(UnitAddCircle,ℝ)) (x : ℝ) :
    HasDerivAt (K.weightedAverage μ w) (K.derivative.weightedAverage μ w x) x := by
  obtain ⟨C,hC0,hC⟩ := K.derivative.bounded hL
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x z => w z*K.circleTest x z)
    (F' := fun x z => w z*K.derivative.circleTest x z)
    (μ := (μ : Measure UnitAddCircle)) (bound := fun _ => ‖w‖*C)
    (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall (fun u => (w.continuous.mul (K.circleTest u).continuous).aestronglyMeasurable))
    ((w.continuous.mul (K.circleTest x).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (w.continuous.mul (K.derivative.circleTest x).continuous).aestronglyMeasurable
    (ae_of_all _ (fun z u _ => by
      rw [norm_mul]
      exact mul_le_mul (w.norm_coe_le_norm z)
        (by simpa only [K.derivative.circleTest_rep,Real.norm_eq_abs] using hC (u-L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)))
        (norm_nonneg _) (norm_nonneg _)))
    (integrable_const _) ?_).2
  exact ae_of_all _ (fun z u _ => by
    simp_rw [K.circleTest_rep,K.derivative.circleTest_rep]
    simpa only [derivative,Function.comp_def,mul_one,id_eq] using!
      ((K.smooth.differentiable (by simp) (u-L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))).hasDerivAt.comp u
        ((hasDerivAt_id u).sub_const (L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)))).const_mul (w z))

theorem weightedAverage_smooth (K : ScalarPeriodicKernel L) (hL : 0<L)
    (μ : ProbabilityMeasure UnitAddCircle) (w : C(UnitAddCircle,ℝ)) :
    ContDiff ℝ ∞ (K.weightedAverage μ w) := by
  have hh (n : ℕ) : ∀ J : ScalarPeriodicKernel L, ContDiff ℝ n (J.weightedAverage μ w) := by
    induction n with
    | zero =>
      intro J
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        (fun x => (J.weightedAverage_hasDerivAt hL μ w x).continuousAt))
    | succ n ih =>
      intro J
      rw [show ((n+1:ℕ):ℕ∞ω)=(n:ℕ∞ω)+1 by simp,contDiff_succ_iff_deriv]
      refine ⟨fun x => (J.weightedAverage_hasDerivAt hL μ w x).differentiableAt,?_,?_⟩
      · simp
      · rw [show deriv (J.weightedAverage μ w)=J.derivative.weightedAverage μ w from
          funext (fun x => (J.weightedAverage_hasDerivAt hL μ w x).deriv)]
        exact ih J.derivative
  exact contDiff_infty.mpr (fun n => hh n K)

def gaussian (L ε : ℝ) (hL : 0<L) (he : 0<ε) : ScalarPeriodicKernel L where
  value := periodicGaussian L ε
  smooth := periodicGaussian_smooth L ε hL he
  periodic := periodicGaussian_periodic L ε hL

end ScalarPeriodicKernel
end
end LSV
