import LSV.WeakSpatialTestsCommonAE
import LSV.ClosedWeakRootChain
import LSV.RootWeightedIntegralEstimate
import LSV.DensityRootStrongConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The weak chain rule on the same space-time density, with genuine
spatial fibres on one full-measure set. The exact moment exponent is
beta=r/(2-r); neither an extra moment nor a candidate root derivative is
assumed. The zero-density condition is supplied by the represented energy. -/
theorem spaceTime_weighted_root_chain (κ : Measure ℝ) [SFinite κ]
    (p D w : ℝ×(ℝ×ℝ)→ℝ) (hp : Integrable p (κ.prod volume))
    (hD : Integrable D (κ.prod volume))
    (hp0 : ∀ᵐ z ∂κ.prod volume,0≤p z) (hw0 : ∀ᵐ z ∂κ.prod volume,0<w z)
    (hz : ∀ᵐ z ∂κ.prod volume,p z=0→D z=0) (v : ℝ×ℝ)
    (hweak : ∀ ψ : smoothCompactSpaceTimeTests,
      (∫ z,D z*ψ z ∂κ.prod volume)=-(∫ z,p z*spaceTimeTestSpatialDerivative v ψ z ∂κ.prod volume))
    (r : ℝ) (hr : 1<r) (hr2 : r<2)
    (hE : Integrable (fun z=>w z*(D z)^2/p z) (κ.prod volume))
    (hM : Integrable (fun z=>p z*(w z)^(-(r/(2-r)))) (κ.prod volume)) :
    MemLp (fun z=>(p z)^(1/r)) (ENNReal.ofReal r) (κ.prod volume) ∧
    MemLp (fun z=>rootGradient (1/r) (p z) (D z)) (ENNReal.ofReal r) (κ.prod volume) ∧
    (∀ᵐ t ∂κ,HasWeakDirectionalDerivative (fun z=>(p (t,z))^(1/r))
      (fun z=>rootGradient (1/r) (p (t,z)) (D (t,z))) v) ∧
    (∫ z,|rootGradient (1/r) (p z) (D z)|^r ∂κ.prod volume)≤
      (1/r)^r*(∫ z,w z*(D z)^2/p z ∂κ.prod volume)^(r/2)*
        (∫ z,p z*(w z)^(-(r/(2-r))) ∂κ.prod volume)^(1-r/2) := by
  have hG:=weighted_rootGradient_integral_estimate p D w r hr hr2 hp0 hw0 hz hE hM
  have hgm : AEStronglyMeasurable (fun z=>rootGradient (1/r) (p z) (D z)) (κ.prod volume):=
    ((hp.aemeasurable.pow_const (1/r-1)).aestronglyMeasurable.const_mul (1/r)).mul hD.aestronglyMeasurable
  refine ⟨density_root_memLp _ p r (by linarith) hp hp0,
    memLp_of_integrable_abs_rpow _ r (by linarith) hgm hG.1,?_,hG.2⟩
  have hf:=weak_spaceTime_spatial_fibres κ p D hp hD v hweak
  filter_upwards [hf,Measure.ae_ae_of_ae_prod hp0,hG.1.prod_right_ae] with t ht hp0t hGt
  exact (weak_density_root_chain_closed (fun z=>p (t,z)) (fun z=>D (t,z))
    ht.1 ht.2.1 hp0t v ht.2.2 r hr hr2 hGt).2.2

end
end LSV
