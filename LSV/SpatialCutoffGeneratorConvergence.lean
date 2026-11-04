import LSV.SpatialCutoffPairingConvergence

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace LSV
noncomputable section

def spatialFluxGeneratorPairing (F : Fin 4→ℝ×(ℝ×ℝ)→ℝ)
    (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  ∑ i : Fin 4,spatialGeneratorJet φ i w.2*F i w

theorem spatialFluxGeneratorPairing_integrable (μ : Measure (ℝ×(ℝ×ℝ)))
    (F : Fin 4→ℝ×(ℝ×ℝ)→ℝ) (hF : ∀ i,Integrable (F i) μ)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (B : ℝ) (hB : 0≤B)
    (hb : ∀ i z,|spatialTestJet φ i z|≤B) :
    Integrable (spatialFluxGeneratorPairing F φ) μ :=
  integrable_finsetSum _ (fun i _=>(spatialCutoffTest_flux_pairing_tendsto μ (F i) (hF i)
    φ hφ B hB hb i).1)

/-- The whole generator converges after actual cutoff removal. The only
coefficient assumption is integrability of its four fluxes. -/
theorem spatialFluxGeneratorPairing_cutoff_tendsto (μ : Measure (ℝ×(ℝ×ℝ)))
    (F : Fin 4→ℝ×(ℝ×ℝ)→ℝ) (hF : ∀ i,Integrable (F i) μ)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (B : ℝ) (hB : 0≤B)
    (hb : ∀ i z,|spatialTestJet φ i z|≤B) :
    Tendsto (fun n=>∫ w,spatialFluxGeneratorPairing F (spatialCutoffTest n φ) w ∂μ) atTop
      (𝓝 (∫ w,spatialFluxGeneratorPairing F φ w ∂μ)) := by
  obtain ⟨M,hM,hbM⟩:=spatialCutoffTest_uniform_jet_bound φ hφ B hB hb
  have hi (n : ℕ) (i : Fin 4) : Integrable
      (fun w=>spatialGeneratorJet (spatialCutoffTest n φ) i w.2*F i w) μ:=
    (spatialCutoffTest_flux_pairing_tendsto μ (F i) (hF i) (spatialCutoffTest n φ)
      (spatialCutoffTest_smooth n φ hφ) M hM (hbM n) i).1
  have hj (i : Fin 4) : Integrable (fun w=>spatialGeneratorJet φ i w.2*F i w) μ:=
    (spatialCutoffTest_flux_pairing_tendsto μ (F i) (hF i) φ hφ B hB hb i).1
  have hsum:=tendsto_finsetSum Finset.univ (fun i _=>
    (spatialCutoffTest_flux_pairing_tendsto μ (F i) (hF i) φ hφ B hB hb i).2)
  have he (n : ℕ) : (∫ w,spatialFluxGeneratorPairing F (spatialCutoffTest n φ) w ∂μ)=
      ∑ i : Fin 4,∫ w,spatialGeneratorJet (spatialCutoffTest n φ) i w.2*F i w ∂μ:=
    integral_finsetSum _ (fun i _=>hi n i)
  have he' : (∫ w,spatialFluxGeneratorPairing F φ w ∂μ)=
      ∑ i : Fin 4,∫ w,spatialGeneratorJet φ i w.2*F i w ∂μ:=
    integral_finsetSum _ (fun i _=>hj i)
  simpa only [he,he'] using hsum

end
end LSV
