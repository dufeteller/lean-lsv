import LSV.NarrowStrongDensityIdentification

open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The first marginal of an integrable nonnegative joint density is its
literal factor integral. No everywhere finiteness of the fibres is assumed. -/
theorem spatial_density_map_fst (p : (ℝ×ℝ)→ℝ) (hp : Integrable p volume)
    (hpos : ∀ᵐ z ∂volume,0≤p z) :
    (volume.withDensity (fun z=>ENNReal.ofReal (p z))).map Prod.fst=
      volume.withDensity (fun x=>ENNReal.ofReal (∫ y,p (x,y) ∂volume)) := by
  letI := isFiniteMeasure_withDensity_ofReal hp.hasFiniteIntegral
  have hpi : Integrable (fun x=>∫ y,p (x,y) ∂volume) volume:=hp.integral_prod_left
  letI := isFiniteMeasure_withDensity_ofReal hpi.hasFiniteIntegral
  have hp0 : ∀ᵐ x ∂volume,0≤∫ y,p (x,y) ∂volume:=
    (Measure.ae_ae_of_ae_prod hpos).mono (fun x hx=>integral_nonneg_of_ae hx)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  rw [integral_map_of_stronglyMeasurable measurable_fst h.continuous.stronglyMeasurable,
    integral_withDensity_ofReal _ _ hp.aemeasurable hpos,
    integral_withDensity_ofReal _ _ hpi.aemeasurable hp0]
  have hi : Integrable (fun z=>p z*h z.1) volume:=
    hp.mul_bdd (h.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ (fun z=>h.norm_coe_le_norm z.1))
  change (∫ z,p z*h z.1 ∂(volume : Measure ℝ).prod volume)=_
  rw [integral_prod _ hi]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by simpa using integral_mul_const (h x) (fun y=>p (x,y)))

end
end LSV
