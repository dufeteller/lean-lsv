import LSV.ScalarResolventPrimitive

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarResolventTimeField_sub (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    scalarResolventTimeField (fun y=>f y-g y) x=scalarResolventTimeField f x-scalarResolventTimeField g x := by
  have hi (h : ℝ → ℝ) (hh : Integrable h) : Integrable (fun y=>scalarResolventFeature y x*h y) := by
    have hm : AEStronglyMeasurable (fun y=>scalarResolventFeature y x) volume :=
      (scalarResolventFeature_measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    apply hh.bdd_mul hm (c := 1)
    exact ae_of_all _ (fun y=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (scalarResolventFeature_bounds y x).1]
      exact (scalarResolventFeature_bounds y x).2)
  simp only [scalarResolventTimeField,scalarResolventAdjoint,mul_sub]
  rw [integral_sub (hi f hf) (hi g hg)]
  ring

/-- Subtraction of L1 space-time primitives is valid at every time as an
almost-everywhere spatial identity. -/
theorem scalar_time_primitive_sub
    (u v f g : ℝ × ℝ → ℝ) (T : ℝ)
    (hf : Integrable f ((volume.restrict (Ioc 0 T)).prod volume))
    (hg : Integrable g ((volume.restrict (Ioc 0 T)).prod volume))
    (hu : ∀ t∈Icc 0 T,(fun x=>u (t,x)) =ᵐ[volume] (fun x=>u (0,x)+∫ s in 0..t,f (s,x)))
    (hv : ∀ t∈Icc 0 T,(fun x=>v (t,x)) =ᵐ[volume] (fun x=>v (0,x)+∫ s in 0..t,g (s,x)))
    (t : ℝ) (ht : t∈Icc 0 T) :
    (fun x=>u (t,x)-v (t,x)) =ᵐ[volume]
      (fun x=>u (0,x)-v (0,x)+∫ s in 0..t,(f (s,x)-g (s,x))) := by
  have hfi : ∀ᵐ x ∂volume,IntervalIntegrable (fun s=>f (s,x)) volume 0 t := by
    have hh := (hf.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)).prod_left_ae
    exact hh.mono (fun x hx=>(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hx)
  have hgi : ∀ᵐ x ∂volume,IntervalIntegrable (fun s=>g (s,x)) volume 0 t := by
    have hh := (hg.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)).prod_left_ae
    exact hh.mono (fun x hx=>(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hx)
  filter_upwards [hu t ht,hv t ht,hfi,hgi] with x hx hy hfx hgx
  rw [hx,hy,intervalIntegral.integral_sub hfx hgx]
  ring

/-- Integrability and a common L1 bound of the actual difference time field
are consequences of the coefficient bound and unit masses. -/
theorem scalar_resolvent_difference_time_data
    (q ν : ℝ → ProbabilityMeasure ℝ) (a p r : ℝ × ℝ → ℝ) (T A : ℝ)
    (ha : Measurable a) (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ z,0≤p z) (hr0 : ∀ z,0≤r z)
    (hb : ∀ t∈Ioc 0 T,∀ x,|a (t,x)|≤A)
    (hps : ∀ t∈Ioc 0 T,Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1)
    (hrs : ∀ t∈Ioc 0 T,Integrable (fun x=>r (t,x)) ∧ (∫ x,r (t,x))=1)
    (heq : HasScalarDensityResolventEvolution q a p T)
    (heν : HasScalarDensityResolventEvolution ν a r T) :
    let v := fun z : ℝ × ℝ => scalarResolventTimeField (fun y=>a (z.1,y)*(p (z.1,y)-r (z.1,y))) z.2
    Integrable v ((volume.restrict (Ioc 0 T)).prod volume) ∧
    (∀ t∈Ioc 0 T,Integrable (fun x=>v (t,x)) ∧ (∫ x,‖v (t,x)‖)≤2*A) ∧
    (∀ t∈Icc 0 T,(fun x=>scalarResolventPotential (q t) x-scalarResolventPotential (ν t) x) =ᵐ[volume]
      (fun x=>scalarResolventPotential (q 0) x-scalarResolventPotential (ν 0) x+∫ s in 0..t,v (s,x))) := by
  let f := fun z : ℝ × ℝ=>a z*p z
  let g := fun z : ℝ × ℝ=>a z*r z
  let v := fun z : ℝ × ℝ=>scalarResolventTimeField (fun y=>a (z.1,y)*(p (z.1,y)-r (z.1,y))) z.2
  have hfi := scalar_density_flux_spacetime_L1 a p T A ha hp hp0 hb hps
  have hgi := scalar_density_flux_spacetime_L1 a r T A ha hr hr0 hb hrs
  have hpD := scalar_resolvent_time_primitive q a p T A ha hp hp0 hb hps heq
  have hrD := scalar_resolvent_time_primitive ν a r T A ha hr hr0 hb hrs heν
  have hslice (s : ℝ) (hs : s∈Ioc 0 T) :
      Integrable (fun x=>f (s,x)) ∧ Integrable (fun x=>g (s,x)) ∧
        (∫ x,‖f (s,x)‖)≤A ∧ (∫ x,‖g (s,x)‖)≤A := by
    have one (k : ℝ × ℝ → ℝ) (hk0 : ∀ z,0≤k z)
        (hks : Integrable (fun x=>k (s,x)) ∧ (∫ x,k (s,x))=1) :
        Integrable (fun x=>a (s,x)*k (s,x)) ∧ (∫ x,‖a (s,x)*k (s,x)‖)≤A := by
      have ham : AEStronglyMeasurable (fun x=>a (s,x)) volume :=
        (ha.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have hi : Integrable (fun x=>a (s,x)*k (s,x)) := hks.1.bdd_mul ham
        (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hb s hs x))
      refine ⟨hi,?_⟩
      calc
        _ ≤ ∫ x,A*k (s,x) := integral_mono hi.norm (hks.1.const_mul A) (fun x=>by
          rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hk0 _)]
          exact mul_le_mul_of_nonneg_right (hb s hs x) (hk0 _))
        _ = A := by rw [integral_const_mul,hks.2,mul_one]
    have h1 := one p hp0 (hps s hs)
    have h2 := one r hr0 (hrs s hs)
    exact ⟨h1.1,h2.1,h1.2,h2.2⟩
  have he (s : ℝ) (hs : s∈Ioc 0 T) (x : ℝ) :
      v (s,x)=scalarResolventTimeField (fun y=>f (s,y)) x-scalarResolventTimeField (fun y=>g (s,y)) x := by
    dsimp only [v,f,g]
    simp_rw [mul_sub]
    exact scalarResolventTimeField_sub _ _ (hslice s hs).1 (hslice s hs).2.1 x
  have hv : Integrable v ((volume.restrict (Ioc 0 T)).prod volume) := by
    have hh := scalarResolventTimeField_spacetime_L1 (fun z=>a z*(p z-r z)) _ (ha.mul (hp.sub hr))
      (by
        have hh : Integrable (fun z=>a z*p z-a z*r z) ((volume.restrict (Ioc 0 T)).prod volume) := hfi.sub hgi
        simpa only [mul_sub] using hh)
    exact hh
  refine ⟨hv,?_,?_⟩
  · intro s hs
    have h1 := scalarResolventTimeField_L1 _ (hslice s hs).1
    have h2 := scalarResolventTimeField_L1 _ (hslice s hs).2.1
    change Integrable (fun x=>v (s,x)) ∧ (∫ x,‖v (s,x)‖)≤2*A
    simp_rw [he s hs]
    refine ⟨h1.1.sub h2.1,?_⟩
    have hh := integral_mono (h1.1.sub h2.1).norm (h1.1.norm.add h2.1.norm)
      (fun x=>norm_sub_le (scalarResolventTimeField (fun y=>f (s,y)) x) (scalarResolventTimeField (fun y=>g (s,y)) x))
    change (∫ x,‖scalarResolventTimeField (fun y=>f (s,y)) x-scalarResolventTimeField (fun y=>g (s,y)) x‖) ≤
      ∫ x,‖scalarResolventTimeField (fun y=>f (s,y)) x‖+‖scalarResolventTimeField (fun y=>g (s,y)) x‖ at hh
    rw [integral_add h1.1.norm h2.1.norm] at hh
    linarith [h1.2,h2.2,(hslice s hs).2.2.1,(hslice s hs).2.2.2]
  · intro t ht
    have hh := scalar_time_primitive_sub
      (fun z=>scalarResolventPotential (q z.1) z.2) (fun z=>scalarResolventPotential (ν z.1) z.2)
      (fun z=>scalarResolventTimeField (fun y=>f (z.1,y)) z.2)
      (fun z=>scalarResolventTimeField (fun y=>g (z.1,y)) z.2) T hpD.1 hrD.1 hpD.2 hrD.2 t ht
    apply hh.trans
    apply ae_of_all
    intro x
    dsimp only
    congr 1
    apply intervalIntegral.integral_congr_ae
    apply ae_of_all
    intro s hs
    have hsT : s∈Ioc 0 T := by
      rw [uIoc_of_le ht.1] at hs
      exact ⟨hs.1,hs.2.trans ht.2⟩
    exact (he s hsT x).symm

end
end LSV
