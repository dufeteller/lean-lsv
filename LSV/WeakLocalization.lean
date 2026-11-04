import LSV.WeakFluxQuotient

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

/-- Compact multiplication makes a locally integrable field globally L1.
No global moment or bound on the field is required. -/
theorem locally_integrable_compact_mul
    (p θ : (ℝ × ℝ) → ℝ) (hp : LocallyIntegrable p volume)
    (hθ : Continuous θ) (hθK : HasCompactSupport θ) :
    Integrable (fun z => θ z*p z) volume := by
  simpa only [smul_eq_mul] using hp.integrable_smul_left_of_hasCompactSupport hθ hθK

def smoothTestMul (θ φ : smoothCompactTests) : smoothCompactTests :=
  ⟨fun z => θ z*φ z,θ.property.1.mul φ.property.1,θ.property.2.mul_right⟩

theorem smoothTestMul_derivative (θ φ : smoothCompactTests) (v z : ℝ × ℝ) :
    smoothTestDerivative v (smoothTestMul θ φ) z =
      smoothTestDerivative v θ z*φ z+θ z*smoothTestDerivative v φ z := by
  have hh := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T v)
    (((θ.property.1.differentiable (by simp) z).hasFDerivAt).mul
      ((φ.property.1.differentiable (by simp) z).hasFDerivAt)).fderiv
  change fderiv ℝ (fun z => θ z*φ z) z v =
    θ z*fderiv ℝ (φ : (ℝ × ℝ) → ℝ) z v+φ z*fderiv ℝ (θ : (ℝ × ℝ) → ℝ) z v at hh
  change fderiv ℝ (fun z => θ z*φ z) z v =
    fderiv ℝ (θ : (ℝ × ℝ) → ℝ) z v*φ z+θ z*fderiv ℝ (φ : (ℝ × ℝ) → ℝ) z v
  rw [hh]
  ring

set_option maxHeartbeats 1000000 in
/-- Localize the ORIGINAL weak derivative by a constructed smooth compact
cutoff. Both localized L1 fields and the additional cutoff derivative are
proved. No weak product formula is used to prove this starting case. -/
theorem weak_derivative_cutoff
    (p D : (ℝ × ℝ) → ℝ) (v : ℝ × ℝ)
    (hw : HasWeakDirectionalDerivative p D v) (θ : smoothCompactTests) :
    Integrable (fun z => θ z*p z) volume ∧
      Integrable (fun z => θ z*D z+smoothTestDerivative v θ z*p z) volume ∧
      HasWeakDirectionalDerivative (fun z => θ z*p z)
        (fun z => θ z*D z+smoothTestDerivative v θ z*p z) v := by
  have hδs : ContDiff ℝ ∞ (smoothTestDerivative v θ) :=
    (θ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hδK : HasCompactSupport (smoothTestDerivative v θ) := θ.property.2.fderiv_apply ℝ v
  have hpθ := locally_integrable_compact_mul p θ hw.1 θ.property.1.continuous θ.property.2
  have hDθ := locally_integrable_compact_mul D θ hw.2.1 θ.property.1.continuous θ.property.2
  have hpδ := locally_integrable_compact_mul p (smoothTestDerivative v θ) hw.1 hδs.continuous hδK
  have hG : Integrable (fun z => θ z*D z+smoothTestDerivative v θ z*p z) volume := hDθ.add hpδ
  refine ⟨hpθ,hG,hpθ.locallyIntegrable,hG.locallyIntegrable,?_⟩
  intro φ
  have hφs : ContDiff ℝ ∞ (smoothTestDerivative v φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have h1 := smooth_test_value_integrable volume (fun z => θ z*D z) hDθ φ
  have h2 := smooth_test_value_integrable volume (fun z => smoothTestDerivative v θ z*p z) hpδ φ
  have h3 := smooth_test_derivative_integrable volume (fun z => θ z*p z) hpθ v φ
  have hh := hw.2.2 (smoothTestMul θ φ)
  simp_rw [smoothTestMul_derivative] at hh
  change (∫ z, D z*(θ z*φ z)) =
    -(∫ z, p z*(smoothTestDerivative v θ z*φ z+θ z*smoothTestDerivative v φ z)) at hh
  have hL : (∫ z, D z*(θ z*φ z)) = (∫ z, (θ z*D z)*φ z) := by
    apply integral_congr_ae; exact ae_of_all _ (fun z => by ring)
  have hR : (∫ z, p z*(smoothTestDerivative v θ z*φ z+θ z*smoothTestDerivative v φ z)) =
      (∫ z, (smoothTestDerivative v θ z*p z)*φ z)+(∫ z, (θ z*p z)*smoothTestDerivative v φ z) := by
    rw [← integral_add h2 h3]
    apply integral_congr_ae; exact ae_of_all _ (fun z => by simp only [Pi.add_apply]; ring)
  rw [hL,hR] at hh
  have hE : (∫ z, (θ z*D z+smoothTestDerivative v θ z*p z)*φ z) =
      (∫ z, (θ z*D z)*φ z)+(∫ z, (smoothTestDerivative v θ z*p z)*φ z) := by
    simp_rw [add_mul]
    exact integral_add h1 h2
  rw [hE]
  linarith

/-- A cutoff identically one on a neighborhood of every point of a compact
set. It is constructed from the existing bump function, not assumed. -/
theorem exists_smooth_cutoff_for_compact (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    ∃ θ : smoothCompactTests, (∀ z, 0 ≤ θ z ∧ θ z ≤ 1) ∧
      ∀ z ∈ K, (θ : (ℝ × ℝ) → ℝ) =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨R,hR0,hR⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℝ × ℝ)
  let b : ContDiffBump (0 : ℝ × ℝ) :=
    { rIn := R
      rOut := R+1
      rIn_pos := hR0
      rIn_lt_rOut := by linarith }
  let θ : smoothCompactTests := ⟨b,b.contDiff,b.hasCompactSupport⟩
  refine ⟨θ,(fun z => ⟨b.nonneg,b.le_one⟩),?_⟩
  intro z hz
  exact b.eventuallyEq_one_of_mem_ball (hR hz)

theorem cutoff_one_and_derivative_zero (θ : smoothCompactTests) (v z : ℝ × ℝ)
    (hθ : (θ : (ℝ × ℝ) → ℝ) =ᶠ[𝓝 z] (fun _ => 1)) :
    θ z=1 ∧ smoothTestDerivative v θ z=0 := by
  refine ⟨hθ.eq_of_nhds,?_⟩
  change fderiv ℝ (θ : (ℝ × ℝ) → ℝ) z v=0
  rw [hθ.fderiv_eq]
  simp

set_option maxHeartbeats 1400000 in
/-- LOCAL weak product rule. The factors and derivatives need only be
locally integrable; in particular V and conditional moment fields need
not be L1 on the whole plane. The mixed local integrability is the exact
analytic requirement. No support, smoothness or boundedness of the factors
and no positive lower density bound is introduced. -/
theorem local_weak_product
    (u U b B : (ℝ × ℝ) → ℝ) (v : ℝ × ℝ)
    (hwu : HasWeakDirectionalDerivative u U v) (hwb : HasWeakDirectionalDerivative b B v)
    (hub : LocallyIntegrable (fun z => u z*b z) volume)
    (huB : LocallyIntegrable (fun z => u z*B z) volume)
    (hUb : LocallyIntegrable (fun z => U z*b z) volume) :
    HasWeakDirectionalDerivative (fun z => u z*b z) (fun z => U z*b z+u z*B z) v := by
  refine ⟨hub,hUb.add huB,?_⟩
  intro φ
  obtain ⟨θ,hθbound,hθone⟩ := exists_smooth_cutoff_for_compact (tsupport (φ : (ℝ × ℝ) → ℝ)) φ.property.2
  obtain ⟨hui,hUi,huc⟩ := weak_derivative_cutoff u U v hwu θ
  obtain ⟨hbi,hBi,hbc⟩ := weak_derivative_cutoff b B v hwb θ
  let δ := smoothTestDerivative v θ
  have hδs : ContDiff ℝ ∞ δ :=
    (θ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hθ2 : Continuous (fun z => θ z*θ z) := θ.property.1.continuous.mul θ.property.1.continuous
  have hθ2K : HasCompactSupport (fun z => θ z*θ z) := θ.property.2.mul_right
  have hθδ : Continuous (fun z => θ z*δ z) := θ.property.1.continuous.mul hδs.continuous
  have hθδK : HasCompactSupport (fun z => θ z*δ z) := θ.property.2.mul_right
  have hmix := locally_integrable_compact_mul _ _ hub hθδ hθδK
  have hprod : Integrable (fun z => (θ z*u z)*(θ z*b z)) volume := by
    convert locally_integrable_compact_mul _ _ hub hθ2 hθ2K using 1
    ext z; ring
  have hcross1 : Integrable (fun z => (θ z*u z)*(θ z*B z+δ z*b z)) volume := by
    convert (locally_integrable_compact_mul _ _ huB hθ2 hθ2K).add hmix using 1
    ext z; simp only [Pi.add_apply]; ring
  have hcross2 : Integrable (fun z => (θ z*U z+δ z*u z)*(θ z*b z)) volume := by
    convert (locally_integrable_compact_mul _ _ hUb hθ2 hθ2K).add hmix using 1
    ext z; simp only [Pi.add_apply]; ring
  have hh := (weak_product_integrable (fun z => θ z*u z) (fun z => θ z*U z+δ z*u z)
    (fun z => θ z*b z) (fun z => θ z*B z+δ z*b z)
    hui hUi hbi hBi hprod hcross1 hcross2 v huc.2.2 hbc.2.2).2.2 φ
  have hL : (∫ z, ((θ z*U z+δ z*u z)*(θ z*b z)+(θ z*u z)*(θ z*B z+δ z*b z))*φ z) =
      (∫ z, (U z*b z+u z*B z)*φ z) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      by_cases hz : z ∈ tsupport (φ : (ℝ × ℝ) → ℝ)
      · obtain ⟨h1,h0⟩ := cutoff_one_and_derivative_zero θ v z (hθone z hz)
        simp [δ,h1,h0]
      · have h0 : φ z=0 := Function.notMem_support.mp (fun h => hz (subset_closure h))
        simp [h0])
  have hR : (∫ z, ((θ z*u z)*(θ z*b z))*smoothTestDerivative v φ z) =
      (∫ z, (u z*b z)*smoothTestDerivative v φ z) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      by_cases hz : z ∈ tsupport (φ : (ℝ × ℝ) → ℝ)
      · obtain ⟨h1,-⟩ := cutoff_one_and_derivative_zero θ v z (hθone z hz)
        simp [h1]
      · have h0 : smoothTestDerivative v φ z=0 := by
          change fderiv ℝ (φ : (ℝ × ℝ) → ℝ) z v=0
          rw [fderiv_of_notMem_tsupport ℝ hz]; simp
        simp [h0])
  rw [hL,hR] at hh
  exact hh
end
end LSV
