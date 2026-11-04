import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- A distributional time increment with a genuine space-time L1 source
is the actual L1 increment. Every compact smooth spatial test is used;
no pointwise or strong primitive identity is assumed. -/
theorem spatial_L1_primitive_of_test_identity
    (ν : Measure ℝ) [SFinite ν] (G : ℝ×(ℝ×ℝ)→ℝ) (hG : Integrable G (ν.prod volume))
    (p p₀ : ℝ×ℝ→ℝ) (hp : Integrable p volume) (hp₀ : Integrable p₀ volume)
    (he : ∀φ : ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      (∫z,φ z*p z)=(∫z,φ z*p₀ z)+∫s,(∫z,φ z*G (s,z)) ∂ν) :
    (∀ᵐz∂volume,p z=p₀ z+∫s,G (s,z) ∂ν) ∧
      (∫z,|p z-p₀ z|)≤∫s,(∫z,|G (s,z)|) ∂ν := by
  have hi : Integrable (fun z=>∫s,G (s,z) ∂ν) volume:=hG.integral_prod_right
  have hae : ∀ᵐz∂volume,p z=p₀ z+∫s,G (s,z) ∂ν := by
    apply ae_eq_of_integral_contDiff_smul_eq hp.locallyIntegrable (hp₀.add hi).locallyIntegrable
    intro φ hφ hc
    obtain ⟨B,hB⟩:=hφ.continuous.bounded_above_of_compact_support hc
    have hpφ:=hp₀.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have hiφ:=hi.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have hGi : Integrable (fun w=>φ w.2*G w) (ν.prod volume):=
      hG.bdd_mul (hφ.continuous.comp continuous_snd).aestronglyMeasurable (ae_of_all _ (fun w=>hB w.2))
    simp only [smul_eq_mul,Pi.add_apply]
    simp_rw [mul_add]
    rw [integral_add hpφ hiφ,he φ hφ hc]
    congr 1
    simpa only [integral_const_mul] using (integral_integral_swap (f := fun s z=>φ z*G (s,z)) hGi)
  refine ⟨hae,?_⟩
  have hn : (∫z,|p z-p₀ z|)=(∫z,‖∫s,G (s,z) ∂ν‖) := by
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    rw [hz,add_sub_cancel_left,Real.norm_eq_abs]
  rw [hn]
  calc
    _≤∫z,(∫s,‖G (s,z)‖ ∂ν) :=
      integral_mono hi.norm hG.norm.integral_prod_right (fun z=>norm_integral_le_integral_norm _)
    _=∫s,(∫z,‖G (s,z)‖) ∂ν := (integral_integral_swap hG.norm).symm
    _=_:=by simp only [Real.norm_eq_abs]

end
end LSV
