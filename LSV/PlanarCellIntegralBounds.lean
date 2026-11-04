import LSV.PlanarCoefficientField

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem planarCellIntegral_slice_integrable (f : ℝ × (ℝ × ℝ) → ℝ)
    (hf : Measurable f) (t h K : ℝ)
    (hb : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,‖f (s,z)‖≤K)
    (z : ℝ × ℝ) : IntegrableOn (fun s=>f (s,z)) (Ioc t (t+h)) := by
  apply (integrable_const K).mono'
    ((hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact hb.mono (fun s hs=>hs z)

theorem planarCellIntegral_norm_bound (f : ℝ × (ℝ × ℝ) → ℝ)
    (t h K : ℝ) (hh : 0≤h)
    (hb : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,‖f (s,z)‖≤K)
    (z : ℝ × ℝ) : ‖planarCellIntegral f t h z‖≤h*K := by
  have hi:=norm_integral_le_of_norm_le_const (hb.mono (fun s hs=>hs z))
  simpa only [planarCellIntegral,Measure.real,Measure.restrict_apply_univ,
    Real.volume_Ioc,add_sub_cancel_left,ENNReal.toReal_ofReal hh,mul_comm] using hi

/-- The common exceptional set of times disappears under the cell
integral, also in the spatial Lipschitz estimate. -/
theorem planarCellIntegral_lipschitz (f : ℝ × (ℝ × ℝ) → ℝ)
    (hf : Measurable f) (t h M : ℝ) (hh : 0≤h)
    (hb : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,‖f (s,z)‖≤M)
    (K : ℝ≥0)
    (hLip : ∀ᵐs∂volume.restrict (Ioc t (t+h)),LipschitzWith K (fun z=>f (s,z))) :
    LipschitzWith (h.toNNReal*K) (planarCellIntegral f t h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hi:=planarCellIntegral_slice_integrable f hf t h M hb
  have hb' : ∀ᵐs∂volume.restrict (Ioc t (t+h)),
      ‖f (s,x)-f (s,y)‖≤(K:ℝ)*dist x y := by
    filter_upwards [hLip] with s hs
    simpa only [Real.dist_eq,Real.norm_eq_abs] using hs.dist_le_mul x y
  have hn:=norm_integral_le_of_norm_le_const hb'
  simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
    add_sub_cancel_left,ENNReal.toReal_ofReal hh] at hn
  simp only [Real.dist_eq,NNReal.coe_mul,Real.coe_toNNReal _ hh,planarCellIntegral]
  rw [←integral_sub (hi x) (hi y)]
  simpa only [Real.norm_eq_abs,mul_comm,mul_left_comm,mul_assoc] using hn

/-- Uniform ellipticity survives time integration. This statement needs
only integrable covariance entries and the quadratic-form inequality almost
everywhere in the time cell. -/
theorem planarCellIntegral_elliptic
    (A C E : ℝ × (ℝ × ℝ) → ℝ) (t h ε : ℝ) (hh : 0≤h) (z : ℝ × ℝ)
    (hA : IntegrableOn (fun s=>A (s,z)) (Ioc t (t+h)))
    (hC : IntegrableOn (fun s=>C (s,z)) (Ioc t (t+h)))
    (hE : IntegrableOn (fun s=>E (s,z)) (Ioc t (t+h)))
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀u v : ℝ,
      ε*(u^2+v^2)≤A (s,z)*u^2+2*C (s,z)*u*v+E (s,z)*v^2) :
    ∀u v : ℝ,h*ε*(u^2+v^2)≤
      planarCellIntegral A t h z*u^2+2*planarCellIntegral C t h z*u*v+
        planarCellIntegral E t h z*v^2 := by
  intro u v
  have ha:=hA.mul_const (u^2)
  have hc:=hC.mul_const (2*u*v)
  have he:=hE.mul_const (v^2)
  have hab:=ha.add hc
  change Integrable (fun s=>A (s,z)*u^2+C (s,z)*(2*u*v))
    (volume.restrict (Ioc t (t+h))) at hab
  have hm:=integral_mono_ae (integrable_const (ε*(u^2+v^2))) (hab.add he)
    (hell.mono (fun s hs=>by
      have hh':=hs u v
      change ε*(u^2+v^2)≤A (s,z)*u^2+C (s,z)*(2*u*v)+E (s,z)*v^2
      nlinarith only [hh']))
  change (∫s in Ioc t (t+h),ε*(u^2+v^2))≤
    ∫s in Ioc t (t+h),A (s,z)*u^2+C (s,z)*(2*u*v)+E (s,z)*v^2 at hm
  rw [integral_add hab he,integral_add ha hc] at hm
  simp only [integral_const,smul_eq_mul,integral_mul_const] at hm
  simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
    add_sub_cancel_left,ENNReal.toReal_ofReal hh] at hm
  change h*(ε*(u^2+v^2))≤
    planarCellIntegral A t h z*u^2+planarCellIntegral C t h z*(2*u*v)+
      planarCellIntegral E t h z*v^2 at hm
  nlinarith only [hm]

end
end LSV
