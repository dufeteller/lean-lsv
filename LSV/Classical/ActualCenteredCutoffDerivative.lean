import LSV.Classical.CenteredWeakCutoff
import LSV.Classical.CenteredOccupationDensity

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def localizedCenteredDensity (L : S.StrongDensityLimit) (χ : ℝ×ℝ→ℝ)
    (w : ℝ×(ℝ×ℝ)) : ℝ := χ w.2*S.centeredDensity L w

def localizedCenteredGradient (L : S.StrongDensityLimit) (D : ℝ×(ℝ×ℝ)→ℝ)
    (χ : ℝ×ℝ→ℝ) (v : ℝ×ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  χ w.2*D (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2))+
    L.density (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2))*fderiv ℝ χ w.2 v

theorem localizedCenteredDensity_measurable (L : S.StrongDensityLimit)
    (χ : ℝ×ℝ→ℝ) (hχ : Measurable χ) : Measurable (S.localizedCenteredDensity L χ) :=
  (hχ.comp measurable_snd).mul (S.centeredDensity_measurable L)

/-- The same actual density has a genuine price derivative after centring
and localization; all compact tests hold on one exceptional set of times. -/
theorem actual_centered_cutoff_price_derivative_timewise (L : S.StrongDensityLimit)
    (D : ℝ×(ℝ×ℝ)→ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (χ : ℝ×ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : ∀ z∈tsupport χ,z+(g.initial.Lx/2,g.initial.Ly/2)∈
      Ioo 0 g.initial.Lx ×ˢ Ioo 0 g.initial.Ly) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      Integrable (fun z=>S.localizedCenteredDensity L χ (t,z)) volume ∧
      Integrable (fun z=>S.localizedCenteredGradient L D χ (1,0) (t,z)) volume ∧
      ∀ φ : smoothCompactTests,
        (∫ z,S.localizedCenteredGradient L D χ (1,0) (t,z)*φ z ∂volume)=
          -(∫ z,S.localizedCenteredDensity L χ (t,z)*smoothTestDerivative (1,0) φ z ∂volume) := by
  have hf:=periodic_price_full_spatial_tests_timewise g.T g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy L.density D hw
  filter_upwards [hf] with t ht
  have htest (ψ : ℝ×ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (hsψ : tsupport ψ⊆Ioo 0 g.initial.Lx ×ˢ Ioo 0 g.initial.Ly) :
      (∫ z,D (t,z)*ψ z ∂rectangleMeasure g.initial.Lx g.initial.Ly)=
        -(∫ z,L.density (t,z)*fderiv ℝ ψ z (1,0) ∂rectangleMeasure g.initial.Lx g.initial.Ly) := by
    apply ht.2.2 ψ hψ
    intro y
    have heL : ψ (g.initial.Lx,y)=0:=image_eq_zero_of_notMem_tsupport
      (fun hz=>(lt_irrefl _) (hsψ hz).1.2)
    have he0 : ψ (0,y)=0:=image_eq_zero_of_notMem_tsupport
      (fun hz=>(lt_irrefl _) (hsψ hz).1.1)
    rw [heL,he0]
  exact centered_rectangle_weak_cutoff_derivative g.initial.Lx g.initial.Ly
    (fun z=>L.density (t,z)) (fun z=>D (t,z)) ht.1 ht.2.1 (1,0) htest χ hχ hcχ hsχ

/-- Factor derivative of the identical localized density. -/
theorem actual_centered_cutoff_factor_derivative_timewise (L : S.StrongDensityLimit)
    (D : ℝ×(ℝ×ℝ)→ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (0,1))
    (χ : ℝ×ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : ∀ z∈tsupport χ,z+(g.initial.Lx/2,g.initial.Ly/2)∈
      Ioo 0 g.initial.Lx ×ˢ Ioo 0 g.initial.Ly) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      Integrable (fun z=>S.localizedCenteredDensity L χ (t,z)) volume ∧
      Integrable (fun z=>S.localizedCenteredGradient L D χ (0,1) (t,z)) volume ∧
      ∀ φ : smoothCompactTests,
        (∫ z,S.localizedCenteredGradient L D χ (0,1) (t,z)*φ z ∂volume)=
          -(∫ z,S.localizedCenteredDensity L χ (t,z)*smoothTestDerivative (0,1) φ z ∂volume) := by
  have hf:=periodic_factor_full_spatial_tests_timewise g.T g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy L.density D hw
  filter_upwards [hf] with t ht
  have htest (ψ : ℝ×ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (hsψ : tsupport ψ⊆Ioo 0 g.initial.Lx ×ˢ Ioo 0 g.initial.Ly) :
      (∫ z,D (t,z)*ψ z ∂rectangleMeasure g.initial.Lx g.initial.Ly)=
        -(∫ z,L.density (t,z)*fderiv ℝ ψ z (0,1) ∂rectangleMeasure g.initial.Lx g.initial.Ly) := by
    apply ht.2.2 ψ hψ
    intro x
    have heL : ψ (x,g.initial.Ly)=0:=image_eq_zero_of_notMem_tsupport
      (fun hz=>(lt_irrefl _) (hsψ hz).2.2)
    have he0 : ψ (x,0)=0:=image_eq_zero_of_notMem_tsupport
      (fun hz=>(lt_irrefl _) (hsψ hz).2.1)
    rw [heL,he0]
  exact centered_rectangle_weak_cutoff_derivative g.initial.Lx g.initial.Ly
    (fun z=>L.density (t,z)) (fun z=>D (t,z)) ht.1 ht.2.1 (0,1) htest χ hχ hcχ hsχ

end ClassicalSelectedFiniteDensitySequence
end
end LSV
