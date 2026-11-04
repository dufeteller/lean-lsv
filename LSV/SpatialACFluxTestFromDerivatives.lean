import LSV.SpatialACFluxTest

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A convenient constructor for the actual Gaussian tests: all temporal
primitive identities follow from the six proved time derivatives. -/
def SpatialACFluxTest.ofDerivatives (R : ℝ)
    (test rate : ℝ×(ℝ×ℝ)→ℝ)
    (hs : ∀ t∈Icc 0 R,ContDiff ℝ ∞ (fun z=>test (t,z)))
    (hrs : ∀ t∈Icc 0 R,ContDiff ℝ ∞ (fun z=>rate (t,z)))
    (hm : ∀ i : Fin 6,Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialTestJet (fun z=>test (w.1,z)) i w.2))
    (hrm : ∀ i : Fin 6,Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialTestJet (fun z=>rate (w.1,z)) i w.2))
    (B : ℝ) (hB : 0≤B)
    (hb : ∀ t∈Icc 0 R,∀ i z,|spatialTestJet (fun z=>test (t,z)) i z|≤B)
    (hrb : ∀ t∈Icc 0 R,∀ i z,|spatialTestJet (fun z=>rate (t,z)) i z|≤B)
    (hd : ∀ t∈Icc 0 R,∀ i z,
      HasDerivAt (fun s=>spatialTestJet (fun z=>test (s,z)) i z)
        (spatialTestJet (fun z=>rate (t,z)) i z) t) : SpatialACFluxTest R where
  test:=test
  rate:=rate
  test_smooth:=hs
  rate_smooth:=hrs
  test_jet_measurable:=hm
  rate_jet_measurable:=hrm
  bound:=B
  bound_nonnegative:=hB
  test_bound:=hb
  rate_bound:=hrb
  primitive:=by
    intro t ht i z
    have hi : IntervalIntegrable (fun s=>spatialTestJet (fun z=>rate (s,z)) i z) volume 0 t:=by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      apply (integrable_const B).mono'
        (((hrm i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simpa only [Real.norm_eq_abs,Function.comp_apply,id_eq] using
        hrb s ⟨hs.1.le,hs.2.trans ht.2⟩ i z
    have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs=>
      hd s (by rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1,hs.2.trans ht.2⟩) i z) hi
    linarith only [he]

end
end LSV
