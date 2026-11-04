import LSV.ScalarMollifiedResolventEvolution
import LSV.ScalarDensitySelfEnergy

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Uniform L2 occupation estimate for the explicit spatial mollifications
of ANY narrowly continuous scalar Fokker--Planck probability curve. No density,
initial moment, score estimate or regularity of the original coefficient is
assumed. In particular the constant is independent of the smoothing index. -/
theorem scalar_measure_mollified_uniform_L2
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (T amin amax : ℝ) (hT : 0<T) (hmin : 0<amin)
    (hb : ∀ t∈Icc 0 T,∀ x,amin≤a (t,x) ∧ a (t,x)≤amax)
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t∈Icc 0 T,(∫ x,f x ∂(q t : Measure ℝ))=(∫ x,f x ∂(q 0 : Measure ℝ))+
        ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ))
    (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => (scalarMollifiedLaw n (q z.1) z.2)^2)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
    amin*(∫ z : ℝ × ℝ,(scalarMollifiedLaw n (q z.1) z.2)^2
      ∂((volume.restrict (Ioc 0 T)).prod volume))≤1/2+amax*T := by
  let Q := fun t => scalarMollifiedProbability n (q t)
  let p := fun z : ℝ × ℝ => scalarMollifiedLaw n (q z.1) z.2
  let c := fun z : ℝ × ℝ => scalarMollifiedVariance n (q z.1) (fun y => a (z.1,y)) amin z.2
  let f := fun z : ℝ × ℝ => c z*p z
  let v := fun z : ℝ × ℝ => scalarResolventTimeField (fun y => f (z.1,y)) z.2
  have hQ : Continuous Q := (scalarMollifiedProbability_continuous n).comp hq
  have hp : Measurable p := scalarMollifiedLaw_joint_measurable q hq n
  have hc : Measurable c := scalarMollifiedVariance_joint_measurable q hq a ha n amin
  have hp0 (z : ℝ × ℝ) : 0≤p z := scalarMollifiedLaw_nonnegative n (q z.1) z.2
  have hmass (s : ℝ) : Integrable (fun x => p (s,x)) ∧ (∫ x,p (s,x))=1 :=
    scalarMollifiedLaw_integrable_mass n (q s)
  have hden (s : ℝ) : volume.withDensity (fun x => ENNReal.ofReal (p (s,x)))=(Q s : Measure ℝ) := rfl
  have hcb (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) : amin≤c (s,x) ∧ c (s,x)≤amax :=
    scalarMollifiedVariance_bounds n (q s) (fun y => a (s,y))
      (ha.comp (measurable_const.prodMk measurable_id)) amin amax hmin.le (hb s hs) x
  have hca (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) : |c (s,x)|≤amax := by
    rw [abs_of_nonneg (hmin.le.trans (hcb s hs x).1)]
    exact (hcb s hs x).2
  have he := scalarMollified_resolvent_evolution q hq a ha T amin amax hT.le hmin.le hb heq n
  have hpD := scalar_resolvent_time_primitive Q c p T amax hc hp hp0
    (fun s hs => hca s ⟨hs.1.le,hs.2⟩) (fun s _ => hmass s) he
  obtain ⟨M,hM,hpbound⟩ := scalarMollifiedLaw_uniform_bound n
  have hpn (z : ℝ × ℝ) : ‖p z‖≤M := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hp0 z)]
    exact hpbound (q z.1) z.2
  have hsq (s : ℝ) : Integrable (fun x => p (s,x)^2) ∧ (∫ x,p (s,x)^2)≤M :=
    probability_density_square_bound _ (hp.comp (measurable_const.prodMk measurable_id))
      (fun x => hp0 (s,x)) (hmass s).1 (hmass s).2 M (ae_of_all _ (hpbound (q s)))
  have hp2 (s : ℝ) : MemLp (fun x => p (s,x)) 2 volume :=
    (memLp_two_iff_integrable_sq
      (hp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr (hsq s).1
  have hfi (s : ℝ) (hs : s∈Icc 0 T) : Integrable (fun x => f (s,x)) :=
    (hmass s).1.bdd_mul (hc.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hca s hs x))
  have hf0 (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) : 0≤f (s,x) :=
    mul_nonneg (hmin.le.trans (hcb s hs x).1) (hp0 _)
  have hfb (s : ℝ) (hs : s∈Icc 0 T) : (∫ x,‖f (s,x)‖)≤amax := by
    have hh := integral_mono (hfi s hs).norm ((hmass s).1.const_mul amax) (fun x => by
      change ‖c (s,x)*p (s,x)‖≤amax*p (s,x)
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hp0 _)]
      exact mul_le_mul_of_nonneg_right (hca s hs x) (hp0 _))
    simpa only [integral_const_mul,(hmass s).2,mul_one] using hh
  have hf2 (s : ℝ) (hs : s∈Icc 0 T) : MemLp (fun x => f (s,x)) 2 volume := by
    apply (hp2 s).of_le_mul ((hc.mul hp).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (c := amax)
    exact ae_of_all _ (fun x => by
      change ‖c (s,x)*p (s,x)‖≤amax*‖p (s,x)‖
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hca s hs x) (norm_nonneg _))
  have hvi (s : ℝ) (hs : s∈Icc 0 T) : Integrable (fun x => v (s,x)) ∧ (∫ x,‖v (s,x)‖)≤amax := by
    have hh := scalarResolventTimeField_L1 _ (hfi s hs)
    exact ⟨hh.1,hh.2.trans (hfb s hs)⟩
  have hchain := scalar_density_self_energy_chain Q hQ p v hp hp0 T M amax hT hM
    (fun s _ => (hmass s).1) (fun s _ => hden s) (fun s _ => ae_of_all _ (hpbound (q s)))
    hpD.1 (fun s hs => (hvi s hs).1) (fun s hs => (hvi s hs).2) hpD.2
  have hpoint (s : ℝ) (hs : s∈Icc 0 T) :
      2*(∫ x,v (s,x)*p (s,x))+amin*(∫ x,p (s,x)^2)≤amax := by
    have hpair := scalarResolventTimeField_self_pairing (Q s) (fun x => p (s,x)) (fun x => f (s,x))
      (hp.comp (measurable_const.prodMk measurable_id)) (fun x => hp0 (s,x)) (hmass s).1 (hp2 s)
      (hfi s hs) (hf2 s hs) (hden s)
    have hform := scalarResolvent_self_form_bound (Q s) (fun x => p (s,x)) (fun x => f (s,x))
      (hp2 s) (hf2 s hs) (hfi s hs) (fun x => hp0 (s,x)) (hf0 s hs) amin
      (fun x => mul_le_mul_of_nonneg_right (hcb s hs x).1 (hp0 _))
    have hfm : (∫ x,f (s,x))≤amax := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hf0 s hs _)] using hfb s hs
    dsimp only [v] at ⊢
    rw [hpair]
    exact hform.2.trans hfm
  have hp2global := scalarMollifiedLaw_spacetime_memLp_two q hq T n
  have hsqi : Integrable (fun z => p z^2) ((volume.restrict (Ioc 0 T)).prod volume) :=
    (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp2global
  have hvp : Integrable (fun z => v z*p z) ((volume.restrict (Ioc 0 T)).prod volume) :=
    hpD.1.mul_bdd hp.aestronglyMeasurable (ae_of_all _ hpn)
  have htime : IntervalIntegrable (fun s => ∫ x,v (s,x)*p (s,x)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hvp.integral_prod_left
  have htimeSq : IntervalIntegrable (fun s => ∫ x,p (s,x)^2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hsqi.integral_prod_left
  have hint := intervalIntegral.integral_mono_on hT.le
    ((htime.const_mul 2).add (htimeSq.const_mul amin)) (intervalIntegrable_const)
    (fun s hs => hpoint s hs)
  rw [intervalIntegral.integral_add (htime.const_mul 2) (htimeSq.const_mul amin),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,← hchain] at hint
  have hE0 := (scalarResolventPairing_bounds (Q 0) (Q 0)).2
  have hET := (scalarResolventPairing_bounds (Q T) (Q T)).1
  refine ⟨hsqi,?_⟩
  change amin*(∫ z,p z^2 ∂((volume.restrict (Ioc 0 T)).prod volume))≤_
  rw [integral_prod _ hsqi,← intervalIntegral.integral_of_le hT.le]
  nlinarith

end
end LSV
