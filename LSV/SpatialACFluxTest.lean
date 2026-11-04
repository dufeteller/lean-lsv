import LSV.SpatialACTestPairing
import LSV.SpatialCutoffGeneratorConvergence
import LSV.IntegrableWeightedTimePrimitive

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LSV
noncomputable section

/-- A time-dependent spatial test with actual first/second derivatives.
Only temporal primitive identities are stored, never a weak equation. -/
structure SpatialACFluxTest (R : ℝ) where
  test : ℝ×(ℝ×ℝ)→ℝ
  rate : ℝ×(ℝ×ℝ)→ℝ
  test_smooth : ∀ t∈Icc 0 R,ContDiff ℝ ∞ (fun z=>test (t,z))
  rate_smooth : ∀ t∈Icc 0 R,ContDiff ℝ ∞ (fun z=>rate (t,z))
  test_jet_measurable : ∀ i : Fin 6,Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialTestJet (fun z=>test (w.1,z)) i w.2)
  rate_jet_measurable : ∀ i : Fin 6,Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialTestJet (fun z=>rate (w.1,z)) i w.2)
  bound : ℝ
  bound_nonnegative : 0≤bound
  test_bound : ∀ t∈Icc 0 R,∀ i z,|spatialTestJet (fun z=>test (t,z)) i z|≤bound
  rate_bound : ∀ t∈Icc 0 R,∀ i z,|spatialTestJet (fun z=>rate (t,z)) i z|≤bound
  primitive : ∀ t∈Icc 0 R,∀ i z,
    spatialTestJet (fun z=>test (t,z)) i z=
      spatialTestJet (fun z=>test (0,z)) i z+
      ∫ s in 0..t,spatialTestJet (fun z=>rate (s,z)) i z

namespace SpatialACFluxTest
variable {R : ℝ} (Φ : SpatialACFluxTest R)

def generatorRate (i : Fin 4) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  spatialGeneratorJet (fun z=>Φ.rate (w.1,z)) i w.2

def generatorTest (i : Fin 4) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  spatialGeneratorJet (fun z=>Φ.test (w.1,z)) i w.2

theorem generatorRate_measurable (i : Fin 4) : Measurable (Φ.generatorRate i) := by
  fin_cases i
  · exact ((Φ.rate_jet_measurable 3).sub (Φ.rate_jet_measurable 1)).div_const 2
  · exact Φ.rate_jet_measurable 4
  · exact (Φ.rate_jet_measurable 5).div_const 2
  · exact Φ.rate_jet_measurable 2

theorem generatorTest_measurable (i : Fin 4) : Measurable (Φ.generatorTest i) := by
  fin_cases i
  · exact ((Φ.test_jet_measurable 3).sub (Φ.test_jet_measurable 1)).div_const 2
  · exact Φ.test_jet_measurable 4
  · exact (Φ.test_jet_measurable 5).div_const 2
  · exact Φ.test_jet_measurable 2

theorem generatorRate_bound (i : Fin 4) (t : ℝ) (ht : t∈Icc 0 R) (z : ℝ×ℝ) :
    |Φ.generatorRate i (t,z)|≤Φ.bound:=
  spatialGeneratorJet_bound _ Φ.bound Φ.bound_nonnegative (Φ.rate_bound t ht) i z

theorem generatorTest_bound (i : Fin 4) (t : ℝ) (ht : t∈Icc 0 R) (z : ℝ×ℝ) :
    |Φ.generatorTest i (t,z)|≤Φ.bound:=
  spatialGeneratorJet_bound _ Φ.bound Φ.bound_nonnegative (Φ.test_bound t ht) i z

theorem generator_primitive (t : ℝ) (ht : t∈Icc 0 R) (i : Fin 4) (z : ℝ×ℝ) :
    Φ.generatorTest i (t,z)=Φ.generatorTest i (0,z)+∫ s in 0..t,Φ.generatorRate i (s,z) := by
  have hi (j : Fin 6) : IntervalIntegrable
      (fun s=>spatialTestJet (fun z=>Φ.rate (s,z)) j z) volume 0 t:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    apply (integrable_const Φ.bound).mono'
      (((Φ.rate_jet_measurable j).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa only [Real.norm_eq_abs,Function.comp_apply,id_eq] using Φ.rate_bound s ⟨hs.1.le,hs.2.trans ht.2⟩ j z
  have h1:=Φ.primitive t ht 1 z; have h2:=Φ.primitive t ht 2 z
  have h3:=Φ.primitive t ht 3 z; have h4:=Φ.primitive t ht 4 z; have h5:=Φ.primitive t ht 5 z
  fin_cases i
  · change (spatialTestJet (fun z=>Φ.test (t,z)) 3 z-spatialTestJet (fun z=>Φ.test (t,z)) 1 z)/2=
      (spatialTestJet (fun z=>Φ.test (0,z)) 3 z-spatialTestJet (fun z=>Φ.test (0,z)) 1 z)/2+
      ∫ s in 0..t,(spatialTestJet (fun z=>Φ.rate (s,z)) 3 z-spatialTestJet (fun z=>Φ.rate (s,z)) 1 z)/2
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (hi 3) (hi 1),h3,h1]
    ring
  · exact h4
  · change spatialTestJet (fun z=>Φ.test (t,z)) 5 z/2=
      spatialTestJet (fun z=>Φ.test (0,z)) 5 z/2+
      ∫ s in 0..t,spatialTestJet (fun z=>Φ.rate (s,z)) 5 z/2
    rw [intervalIntegral.integral_div,h5]
    ring
  · exact h2

/-- Actual two-time source, assembled from four signed integrable fluxes. -/
def source (F : Fin 4→ℝ×(ℝ×ℝ)→ℝ) (r s : ℝ) : ℝ :=
  ∫ z,∑ i : Fin 4,Φ.generatorRate i (r,z)*F i (s,z)

theorem source_measurable (F : Fin 4→ℝ×(ℝ×ℝ)→ℝ) (hF : ∀ i,Measurable (F i)) :
    Measurable (fun rs : ℝ×ℝ=>Φ.source F rs.1 rs.2) := by
  have hm : Measurable (fun w : (ℝ×ℝ)×(ℝ×ℝ)=>
      ∑ i : Fin 4,Φ.generatorRate i (w.1.1,w.2)*F i (w.1.2,w.2)):=
    Finset.measurable_sum _ (fun i _=>
      ((Φ.generatorRate_measurable i).comp (measurable_fst.fst.prodMk measurable_snd)).mul
        ((hF i).comp (measurable_fst.snd.prodMk measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The two-time source is integrable even when the original coefficients
are unbounded; its domination uses the actual L¹ flux budget. -/
theorem source_integrable (F : Fin 4→ℝ×(ℝ×ℝ)→ℝ)
    (hF : ∀ i,Integrable (F i) ((volume.restrict (Ioc 0 R)).prod (volume : Measure (ℝ×ℝ)))) :
    Integrable (fun rs : ℝ×ℝ=>Φ.source F rs.1 rs.2)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 R))) := by
  let μ:=volume.restrict (Ioc 0 R)
  have hi (i : Fin 4) : Integrable (fun w : ℝ×(ℝ×(ℝ×ℝ))=>
      Φ.generatorRate i (w.1,w.2.2)*F i w.2) (μ.prod (μ.prod volume)):=by
    have hb : Integrable (fun w : ℝ×(ℝ×(ℝ×ℝ))=>F i w.2) (μ.prod (μ.prod volume)):=by
      simpa only [one_mul] using (integrable_const (1:ℝ) : Integrable (fun _ : ℝ=>(1:ℝ)) μ).mul_prod (hF i)
    apply hb.bdd_mul (((Φ.generatorRate_measurable i).comp
      (measurable_fst.prodMk measurable_snd.snd)).aestronglyMeasurable)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with w hw
    simpa only [Real.norm_eq_abs,Function.comp_apply] using Φ.generatorRate_bound i w.1 ⟨hw.1.le,hw.2⟩ w.2.2
  have hsum:=integrable_finsetSum Finset.univ (fun i _=>hi i)
  have hassoc:= (measurePreserving_prodAssoc μ μ (volume : Measure (ℝ×ℝ))).integrable_comp_of_integrable hsum
  exact hassoc.integral_prod_left

end SpatialACFluxTest
end
end LSV
