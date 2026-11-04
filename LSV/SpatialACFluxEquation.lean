import LSV.SpatialACFluxPrimitive
import LSV.SpatialACTestPairing

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- AC time testing is a consequence of the spatial weak equation and L¹
fluxes. No time regularity or uniform boundedness of the fluxes is used. -/
theorem spatial_flux_AC_equation (R : ℝ) (hR : 0≤R)
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (F : Fin 4→ℝ×(ℝ×ℝ)→ℝ) (hFm : ∀i,Measurable (F i))
    (hFi : ∀i,Integrable (F i) ((volume.restrict (Ioc 0 R)).prod (volume : Measure (ℝ×ℝ))))
    (heq : ∀ (φ : ℝ×ℝ→ℝ),ContDiff ℝ ∞ φ→∀ B : ℝ,0≤B→
      (∀ i z,|spatialTestJet φ i z|≤B)→∀ t∈Icc 0 R,
      (∫z,φ z ∂(q t : Measure (ℝ×ℝ)))=(∫z,φ z ∂(q 0 : Measure (ℝ×ℝ)))+
        ∫s in 0..t,∫z,spatialFluxGeneratorPairing F φ (s,z))
    (Φ : SpatialACFluxTest R) :
    (∫z,Φ.test (R,z) ∂(q R : Measure (ℝ×ℝ)))=
      (∫z,Φ.test (0,z) ∂(q 0 : Measure (ℝ×ℝ)))+
      (∫s in 0..R,∫z,Φ.rate (s,z) ∂(q s : Measure (ℝ×ℝ)))+
      ∫s in 0..R,Φ.generatorSource F s := by
  have h0 : (0:ℝ)∈Icc 0 R:=⟨le_rfl,hR⟩
  have hRR : R∈Icc 0 R:=⟨hR,le_rfl⟩
  have hrm : Measurable Φ.rate:=by
    simpa only [spatialTestJet,Fin.isValue,Matrix.cons_val_zero] using Φ.rate_jet_measurable 0
  have htb (s : ℝ) (hs : s∈Icc 0 R) (ν : ProbabilityMeasure (ℝ×ℝ)) :
      Integrable (fun z=>Φ.test (s,z)) (ν : Measure (ℝ×ℝ)):=by
    apply (integrable_const Φ.bound).mono' (Φ.test_smooth s hs).continuous.aestronglyMeasurable
    exact ae_of_all _ (fun z=>by simpa only [Real.norm_eq_abs,spatialTestJet,Fin.isValue,Matrix.cons_val_zero] using Φ.test_bound s hs 0 z)
  have hrb : ∀s∈Icc 0 R,∀z,‖Φ.rate (s,z)‖≤Φ.bound:=by
    intro s hs z
    simpa only [Real.norm_eq_abs,spatialTestJet,Fin.isValue,Matrix.cons_val_zero] using Φ.rate_bound s hs 0 z
  have hRateEq (r : ℝ) (hr : r∈Icc 0 R) :
      (∫z,Φ.rate (r,z) ∂(q R : Measure (ℝ×ℝ)))=
        (∫z,Φ.rate (r,z) ∂(q r : Measure (ℝ×ℝ)))+
          ∫s in r..R,Φ.source F r s:=by
    have h1:=heq (fun z=>Φ.rate (r,z)) (Φ.rate_smooth r hr)
      Φ.bound Φ.bound_nonnegative (Φ.rate_bound r hr) R hRR
    have h2:=heq (fun z=>Φ.rate (r,z)) (Φ.rate_smooth r hr)
      Φ.bound Φ.bound_nonnegative (Φ.rate_bound r hr) r hr
    change (∫z,Φ.rate (r,z) ∂(q R : Measure (ℝ×ℝ)))=
      (∫z,Φ.rate (r,z) ∂(q 0 : Measure (ℝ×ℝ)))+∫s in 0..R,Φ.source F r s at h1
    change (∫z,Φ.rate (r,z) ∂(q r : Measure (ℝ×ℝ)))=
      (∫z,Φ.rate (r,z) ∂(q 0 : Measure (ℝ×ℝ)))+∫s in 0..r,Φ.source F r s at h2
    have hi:=Φ.fixed_source_integrable F hFi r hr
    have hir : IntervalIntegrable (fun s=>Φ.source F r s) volume 0 r:=
      hi.mono_set (by simpa only [uIcc_of_le hr.1,uIcc_of_le hR] using Icc_subset_Icc le_rfl hr.2)
    have hrR : IntervalIntegrable (fun s=>Φ.source F r s) volume r R:=
      hi.mono_set (by simpa only [uIcc_of_le hr.2,uIcc_of_le hR] using Icc_subset_Icc hr.1 le_rfl)
    have hh:=intervalIntegral.integral_add_adjacent_intervals hir hrR
    linarith
  have hAC:=spatial_AC_primitive_pairing q hq Φ.rate hrm
    (fun rs=>Φ.source F rs.1 rs.2) (Φ.source_measurable F hFm)
    R Φ.bound hR hrb (Φ.source_integrable F hFi) hRateEq
  have hPrim:=spatial_probability_primitive_pairing_add (q R) Φ.rate hrm
    (fun z=>Φ.test (0,z)) (fun z=>Φ.test (R,z)) (htb 0 h0 (q R)) (htb R hRR (q R))
    R Φ.bound hR hrb (fun z=>Φ.primitive R hRR 0 z)
  rw [←spatial_probability_time_integral_swap (q R) Φ.rate hrm R Φ.bound hR hrb,hAC] at hPrim
  have hInitial:=heq (fun z=>Φ.test (0,z)) (Φ.test_smooth 0 h0)
    Φ.bound Φ.bound_nonnegative (Φ.test_bound 0 h0) R hRR
  let I : ℝ→ℝ:=fun s=>∫z,∑i:Fin 4,Φ.generatorTest i (0,z)*F i (s,z)
  have hIi : Integrable I (volume.restrict (Ioc 0 R)):=by
    exact (spatialFluxGeneratorPairing_integrable _ F hFi (fun z=>Φ.test (0,z))
      (Φ.test_smooth 0 h0) Φ.bound Φ.bound_nonnegative (Φ.test_bound 0 h0)).integral_prod_left
  have hGi:=Φ.generatorSource_integrable F hFi
  have hDelta : (fun s=>Φ.generatorSource F s-I s)=ᵐ[volume.restrict (Ioc 0 R)]
      (fun s=>∫r in 0..s,Φ.source F r s):=by
    filter_upwards [Φ.generatorSource_primitive F hFi] with s hs
    change Φ.generatorSource F s=I s+_ at hs
    linarith
  have hG : (∫s in 0..R,Φ.generatorSource F s)=(∫s in 0..R,I s)+
      ∫s in 0..R,∫r in 0..s,Φ.source F r s:=by
    have hh:=integral_congr_ae hDelta
    rw [integral_sub hGi hIi] at hh
    simp_rw [intervalIntegral.integral_of_le hR]
    linarith
  change (∫z,Φ.test (0,z) ∂(q R : Measure (ℝ×ℝ)))=
    (∫z,Φ.test (0,z) ∂(q 0 : Measure (ℝ×ℝ)))+∫s in 0..R,I s at hInitial
  linarith

end
end LSV
