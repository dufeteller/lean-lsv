import LSV.ScalarResolventPrimitive
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Pairing an L1 function with an essentially bounded density. -/
theorem scalar_bounded_density_pairing_bound (f p : ℝ → ℝ) (M : ℝ)
    (hf : Integrable f) (hp : AEStronglyMeasurable p volume)
    (hb : ∀ᵐ x ∂volume, ‖p x‖≤M) :
    Integrable (fun x=>f x*p x) ∧ ‖∫ x,f x*p x‖≤M*(∫ x,‖f x‖) := by
  have hi := hf.mul_bdd hp hb
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ?_⟩
  rw [← integral_const_mul]
  apply integral_mono_ae hi.norm (hf.norm.const_mul M)
  filter_upwards [hb] with x hx
  rw [norm_mul,mul_comm M]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

/-- Narrow continuity plus a common L-infinity density bound permits every
fixed L1 spatial test, not just continuous tests. Used away from time zero. -/
theorem scalar_L1_density_pairing_continuousOn
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (p : ℝ × ℝ → ℝ) (hp : Measurable p) (hp0 : ∀ z,0≤p z)
    (S : Set ℝ) (M : ℝ) (hM : 0≤M)
    (hb : ∀ t∈S, ∀ᵐ x ∂volume,p (t,x)≤M)
    (hden : ∀ t∈S,volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ))
    (f : ℝ → ℝ) (hf : Integrable f) :
    ContinuousOn (fun t=>∫ x,f x*p (t,x)) S := by
  have hpb (t : ℝ) (ht : t∈S) : ∀ᵐ x ∂volume, ‖p (t,x)‖≤M := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hp0 _)] using hb t ht
  have hpm (t : ℝ) : AEStronglyMeasurable (fun x=>p (t,x)) volume := (hp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  apply Metric.continuousOn_iff.mpr
  intro t ht ε hε
  have hd : 0<ε/(4*(M+1)) := div_pos hε (by positivity)
  obtain ⟨g,hgk,herr,hgc,hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le hd
  obtain ⟨C,hC⟩ := hgc.bounded_above_of_compact_support hgk
  let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hgc C hC
  have hc : Continuous (fun t=>∫ x,g x ∂(q t : Measure ℝ)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction G).comp hq
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=t)) (ε/2) (by positivity)
  have heq (r : ℝ) (hr : r∈S) : (∫ x,g x*p (r,x))=∫ x,g x ∂(q r : Measure ℝ) := by
    have hpr : Measurable (fun x=>p (r,x)) := hp.comp (measurable_const.prodMk measurable_id)
    rw [← hden r hr,integral_withDensity_ofReal _ _ hpr.aemeasurable (ae_of_all _ (fun x=>hp0 (r,x)))]
    simp only [mul_comm]
  have herr' (r : ℝ) (hr : r∈S) :
      |(∫ x,f x*p (r,x))-(∫ x,g x ∂(q r : Measure ℝ))|≤M*(ε/(4*(M+1))) := by
    rw [← heq r hr,← integral_sub
      (scalar_bounded_density_pairing_bound f _ M hf (hpm r) (hpb r hr)).1
      (scalar_bounded_density_pairing_bound g _ M hgi (hpm r) (hpb r hr)).1]
    simp_rw [← sub_mul]
    exact (scalar_bounded_density_pairing_bound (fun x=>f x-g x) _ M
      (hf.sub hgi) (hpm r) (hpb r hr)).2.trans (mul_le_mul_of_nonneg_left herr hM)
  refine ⟨δ,hδ,?_⟩
  intro r hr hrt
  have hx := hclose hrt
  rw [Real.dist_eq] at hx ⊢
  have hsmall : M*(ε/(4*(M+1)))≤ε/4 := by
    have he : M*(ε/(4*(M+1)))=(M/(M+1))*(ε/4) := by field_simp
    rw [he]
    apply mul_le_of_le_one_left (by positivity)
    exact (div_le_one (by positivity)).mpr (by linarith)
  have htri := abs_sub_le (∫ x,f x*p (r,x)) (∫ x,g x ∂(q r : Measure ℝ)) (∫ x,f x*p (t,x))
  have htri' := abs_sub_le (∫ x,g x ∂(q r : Measure ℝ)) (∫ x,g x ∂(q t : Measure ℝ)) (∫ x,f x*p (t,x))
  rw [abs_sub_comm (∫ x,g x ∂(q t : Measure ℝ))] at htri'
  linarith [herr' r hr,herr' t ht]

/-- The genuine time primitive can be paired with any bounded Borel test.
Fubini is justified by the L1 space-time field, not assumed as an extra
energy identity. -/
theorem scalar_primitive_bounded_pairing
    (u v : ℝ × ℝ → ℝ) (T : ℝ)
    (hu : ∀ t∈Icc 0 T, Integrable (fun x=>u (t,x)))
    (hv : Integrable v ((volume.restrict (Ioc 0 T)).prod volume))
    (he : ∀ t∈Icc 0 T,(fun x=>u (t,x)) =ᵐ[volume]
      (fun x=>u (0,x)+∫ s in 0..t,v (s,x)))
    (φ : ℝ → ℝ) (hφ : Measurable φ) (M : ℝ)
    (hb : ∀ᵐ x ∂volume, ‖φ x‖≤M) (t : ℝ) (ht : t∈Icc 0 T) :
    (∫ x,u (t,x)*φ x)-(∫ x,u (0,x)*φ x)=∫ s in 0..t,∫ x,v (s,x)*φ x := by
  have hv' : Integrable v ((volume.restrict (Ioc 0 t)).prod volume) :=
    hv.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  have hP : Integrable (fun x=>∫ s in 0..t,v (s,x)) := by
    simpa only [intervalIntegral.integral_of_le ht.1] using hv'.integral_prod_right
  have hvφ : Integrable (fun z : ℝ × ℝ=>v z*φ z.2)
      ((volume.restrict (Ioc 0 t)).prod volume) :=
    hv'.mul_bdd (hφ.comp measurable_snd).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_snd.ae hb)
  have h0 := (hu 0 ⟨le_rfl,ht.1.trans ht.2⟩).mul_bdd hφ.aestronglyMeasurable hb
  have h1 := hP.mul_bdd hφ.aestronglyMeasurable hb
  have hm : (∫ x,u (t,x)*φ x)=(∫ x,u (0,x)*φ x)+∫ x,(∫ s in 0..t,v (s,x))*φ x := by
    rw [← integral_add h0 h1]
    apply integral_congr_ae
    filter_upwards [he t ht] with x hx
    rw [hx,add_mul]
  have hfub : (∫ x,(∫ s in 0..t,v (s,x))*φ x)=∫ s in 0..t,∫ x,v (s,x)*φ x := by
    simp only [intervalIntegral.integral_of_le ht.1,← integral_mul_const]
    exact (integral_integral_swap hvφ).symm
  rw [hfub] at hm
  linarith

end
end LSV
