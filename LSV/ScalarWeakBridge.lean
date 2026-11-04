import LSV.LocalWeakQuotient
import LSV.WeakMarginalDerivative

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

/-- The scalar weak derivative uses all actual C-infinity compact tests. -/
def HasWeakScalarDerivative (f D : ℝ → ℝ) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable D volume ∧
    ∀ β : scalarCompactTests, (∫ x, D x*β x) = -(∫ x, f x*deriv (β : ℝ → ℝ) x)

/-- A scalar locally integrable field remains locally integrable when lifted
to the plane. Only finite compact rectangles are used, never the infinite
mass of the unused coordinate. -/
theorem locally_integrable_fst (f : ℝ → ℝ) (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun z : ℝ × ℝ => f z.1) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  let I := Prod.fst '' K
  let J := Prod.snd '' K
  have hI : IsCompact I := hK.image continuous_fst
  have hJ : IsCompact J := hK.image continuous_snd
  letI : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr hJ.measure_lt_top.ne
  have hi : Integrable (fun z : ℝ × ℝ => f z.1)
      ((volume.restrict I).prod (volume.restrict J)) :=
    (hf.integrableOn_isCompact hI).comp_fst (volume.restrict J)
  have hibox : IntegrableOn (fun z : ℝ × ℝ => f z.1) (I ×ˢ J) volume := by
    rw [IntegrableOn,Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict]
    exact hi
  exact hibox.mono_set (fun z hz => ⟨⟨z,hz,rfl⟩,⟨z,hz,rfl⟩⟩)

def scalarTestSection (φ : smoothCompactTests) (y : ℝ) : scalarCompactTests :=
  ⟨fun x => φ (x,y),φ.property.1.comp (contDiff_id.prodMk contDiff_const),by
    apply HasCompactSupport.intro (φ.property.2.image continuous_fst)
    intro x hx
    exact Function.notMem_support.mp (fun h => hx ⟨(x,y),subset_closure h,rfl⟩)⟩

theorem scalarTestSection_derivative (φ : smoothCompactTests) (x y : ℝ) :
    deriv (scalarTestSection φ y : ℝ → ℝ) x = smoothTestDerivative (1,0) φ (x,y) := by
  have hd := (φ.property.1.differentiable (by simp) (x,y)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))
  have hh := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) hd.fderiv
  change deriv (fun x => φ (x,y)) x = fderiv ℝ (φ : (ℝ × ℝ) → ℝ) (x,y) (1,0) at hh
  exact hh

/-- Lift a genuine one-dimensional weak derivative to the plane. Each
section of the spatial test is an actual compact smooth scalar test;
Fubini then assembles the identities, without assuming a derivative of a
conditional integral. -/
theorem scalar_weak_derivative_lift
    (f D : ℝ → ℝ) (hw : HasWeakScalarDerivative f D) :
    HasWeakDirectionalDerivative (fun z : ℝ × ℝ => f z.1) (fun z => D z.1) (1,0) := by
  have hfl := locally_integrable_fst f hw.1
  have hDl := locally_integrable_fst D hw.2.1
  refine ⟨hfl,hDl,?_⟩
  intro φ
  have hδs : ContDiff ℝ ∞ (smoothTestDerivative (1,0) φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hδK : HasCompactSupport (smoothTestDerivative (1,0) φ) := φ.property.2.fderiv_apply ℝ (1,0)
  have hLi := local_test_integrable (fun z : ℝ × ℝ => D z.1) hDl φ
  have hRi : Integrable (fun z : ℝ × ℝ => f z.1*smoothTestDerivative (1,0) φ z) volume := by
    simpa only [mul_comm] using locally_integrable_compact_mul (fun z : ℝ × ℝ => f z.1)
      (smoothTestDerivative (1,0) φ) hfl hδs.continuous hδK
  have hLF := integral_prod_symm (fun z : ℝ × ℝ => D z.1*φ z) hLi
  have hRF := integral_prod_symm (fun z : ℝ × ℝ => f z.1*smoothTestDerivative (1,0) φ z) hRi
  change (∫ z, D z.1*φ z) = ∫ y, ∫ x, D x*φ (x,y) at hLF
  change (∫ z, f z.1*smoothTestDerivative (1,0) φ z) = ∫ y, ∫ x, f x*smoothTestDerivative (1,0) φ (x,y) at hRF
  rw [hLF,hRF,← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    have hh := hw.2.2 (scalarTestSection φ y)
    simp_rw [scalarTestSection_derivative] at hh
    exact hh)

def tensorScalarTest (β γ : scalarCompactTests) : smoothCompactTests :=
  ⟨fun z => β z.1*γ z.2,(β.property.1.comp contDiff_fst).mul (γ.property.1.comp contDiff_snd),by
    apply HasCompactSupport.intro (β.property.2.prod γ.property.2)
    intro z hz
    by_cases hx : z.1 ∈ tsupport (β : ℝ → ℝ)
    · have hy : z.2 ∉ tsupport (γ : ℝ → ℝ) := fun hy => hz ⟨hx,hy⟩
      have h0 : γ z.2=0 := Function.notMem_support.mp (fun h => hy (subset_closure h))
      simp [h0]
    · have h0 : β z.1=0 := Function.notMem_support.mp (fun h => hx (subset_closure h))
      simp [h0]⟩

theorem tensorScalarTest_derivative (β γ : scalarCompactTests) (z : ℝ × ℝ) :
    smoothTestDerivative (1,0) (tensorScalarTest β γ) z = deriv (β : ℝ → ℝ) z.1*γ z.2 := by
  have hβ := (β.property.1.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hγ := (γ.property.1.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have hh := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T (1,0)) (hβ.mul hγ).fderiv
  change fderiv ℝ (fun z : ℝ × ℝ => β z.1*γ z.2) z (1,0) =
    β z.1*fderiv ℝ (γ : ℝ → ℝ) z.2 0+γ z.2*fderiv ℝ (β : ℝ → ℝ) z.1 1 at hh
  change fderiv ℝ (fun z : ℝ × ℝ => β z.1*γ z.2) z (1,0) = _
  simpa only [map_zero,mul_zero,zero_mul,zero_add,fderiv_apply_one_eq_deriv,mul_comm] using hh

def scalarUnitTest : scalarCompactTests :=
  ⟨(marginalCutoff 0).normed volume,(marginalCutoff 0).contDiff_normed,(marginalCutoff 0).hasCompactSupport_normed⟩

theorem scalarUnitTest_mass : (∫ y, scalarUnitTest y)=1 := (marginalCutoff 0).integral_normed

set_option maxHeartbeats 1000000 in
/-- Descent is proved with a concrete normalized tensor test. Together
with lifting, this reuses the already verified local two-dimensional
calculus for the scalar moment functions, without new scalar-chain axioms. -/
theorem scalar_weak_derivative_descent
    (f D : ℝ → ℝ) (hf : LocallyIntegrable f volume) (hD : LocallyIntegrable D volume)
    (hw : HasWeakDirectionalDerivative (fun z : ℝ × ℝ => f z.1) (fun z => D z.1) (1,0)) :
    HasWeakScalarDerivative f D := by
  refine ⟨hf,hD,?_⟩
  intro β
  let φ := tensorScalarTest β scalarUnitTest
  have hh := hw.2.2 (tensorScalarTest β scalarUnitTest)
  simp_rw [tensorScalarTest_derivative] at hh
  change (∫ z : ℝ × ℝ, D z.1*(β z.1*scalarUnitTest z.2)) =
    -(∫ z : ℝ × ℝ, f z.1*(deriv (β : ℝ → ℝ) z.1*scalarUnitTest z.2)) at hh
  have hLi : Integrable (fun z : ℝ × ℝ => D z.1*(β z.1*scalarUnitTest z.2)) volume :=
    local_test_integrable _ hw.2.1 φ
  have hδs : ContDiff ℝ ∞ (smoothTestDerivative (1,0) φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hRi0 := locally_integrable_compact_mul (fun z : ℝ × ℝ => f z.1)
    (smoothTestDerivative (1,0) φ) hw.1 hδs.continuous (φ.property.2.fderiv_apply ℝ (1,0))
  have hRi : Integrable (fun z : ℝ × ℝ => f z.1*(deriv (β : ℝ → ℝ) z.1*scalarUnitTest z.2)) volume := by
    simpa only [φ,tensorScalarTest_derivative,mul_comm] using hRi0
  rw [Measure.volume_eq_prod ℝ ℝ] at hh
  rw [integral_prod _ hLi,integral_prod _ hRi] at hh
  simp_rw [← mul_assoc,integral_const_mul,scalarUnitTest_mass,mul_one] at hh
  exact hh

/-- Scalar quotient with weak numerator and denominator, WITHOUT a lower
bound on the denominator. All weighted local integrabilities remain explicit.
This is the analytic step needed for M=(integral Vp)/q. -/
theorem scalar_local_weak_quotient
    (p P q Q : ℝ → ℝ) (hp : HasWeakScalarDerivative p P) (hq : HasWeakScalarDerivative q Q)
    (hnz : ∀ᵐ x ∂volume, q x ≠ 0)
    (hi : LocallyIntegrable (fun x => (q x)⁻¹) volume)
    (hQi : LocallyIntegrable (fun x => Q x/(q x)^2) volume)
    (hpq : LocallyIntegrable (fun x => p x/q x) volume)
    (hPq : LocallyIntegrable (fun x => P x/q x) volume)
    (hpQ : LocallyIntegrable (fun x => p x*Q x/(q x)^2) volume) :
    HasWeakScalarDerivative (fun x => p x/q x) (fun x => P x/q x-p x*Q x/(q x)^2) := by
  have hlp := scalar_weak_derivative_lift p P hp
  have hlq := scalar_weak_derivative_lift q Q hq
  have hqnz : ∀ᵐ z : ℝ × ℝ ∂volume, q z.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae hnz
  have hquot := local_weak_quotient (fun z : ℝ × ℝ => p z.1) (fun z => P z.1)
    (fun z => q z.1) (fun z => Q z.1) (1,0) hlp hlq hqnz
    (locally_integrable_fst _ hi) (locally_integrable_fst _ hQi)
    (locally_integrable_fst _ hpq) (locally_integrable_fst _ hPq) (locally_integrable_fst _ hpQ)
  exact scalar_weak_derivative_descent _ _ hpq (hPq.sub hpQ) hquot
end
end LSV
