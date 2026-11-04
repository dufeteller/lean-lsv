import LSV.FourierFilterTimeControl

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def periodicSpatialConvolution (Lx Ly : ℝ) (K p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  densityTestPairing Lx Ly p (fun u => K (z-u))

theorem periodicSpatialConvolution_continuous (Lx Ly : ℝ) (K p : ℝ × ℝ → ℝ)
    (hK : Continuous K) (hp : Continuous p) : Continuous (periodicSpatialConvolution Lx Ly K p) := by
  apply rectIntegral_parameter_continuous Lx Ly (fun z u => p u*K (z-u))
  exact (hp.comp continuous_snd).mul (hK.comp (continuous_fst.sub continuous_snd))

theorem periodicSpatialConvolution_zero (Lx Ly : ℝ) (K : ℝ × ℝ → ℝ) :
    periodicSpatialConvolution Lx Ly K (fun _ => 0)=(fun _ => 0) := by
  funext z
  simp [periodicSpatialConvolution,densityTestPairing,rectIntegral]

theorem fourierSpatialFilter_eq_convolution (Lx Ly : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ)
    (p : ℝ × ℝ → ℝ) :
    fourierSpatialFilter Lx Ly a p=periodicSpatialConvolution Lx Ly (realFourierPolynomial Lx Ly a) p := rfl

theorem densityTestPairing_sub (Lx Ly : ℝ) (p φ ψ : ℝ × ℝ → ℝ)
    (hp : Continuous p) (hφ : Continuous φ) (hψ : Continuous ψ) :
    densityTestPairing Lx Ly p (fun z => φ z-ψ z)=
      densityTestPairing Lx Ly p φ-densityTestPairing Lx Ly p ψ := by
  have he : (fun z => φ z-ψ z)=(fun z => φ z+(-1)*ψ z) := by funext z; ring
  rw [he,densityTestPairing_add Lx Ly p φ (fun z => (-1)*ψ z) hp hφ (continuous_const.mul hψ),
    densityTestPairing_const_mul]
  ring

/-- A uniform kernel error delta gives exactly delta error against any
probability density. No lower density bound or conditional moment enters. -/
theorem periodic_convolution_uniform_kernel_error (Lx Ly : ℝ) (K H p : ℝ × ℝ → ℝ)
    (hK : Continuous K) (hH : Continuous H) (hp : Continuous p) (hp0 : ∀ z, 0 ≤ p z)
    (hmass : rectIntegral Lx Ly (fun x y => p (x,y))=1) (δ : ℝ)
    (hbound : ∀ z, |K z-H z| ≤ δ) (z : ℝ × ℝ) :
    |periodicSpatialConvolution Lx Ly K p z-periodicSpatialConvolution Lx Ly H p z| ≤ δ := by
  have hshift : Continuous (fun u : ℝ × ℝ => z-u) := continuous_const.sub continuous_id
  unfold periodicSpatialConvolution
  rw [← densityTestPairing_sub Lx Ly p (fun u => K (z-u)) (fun u => H (z-u)) hp (hK.comp hshift) (hH.comp hshift)]
  exact densityTestPairing_uniform_bound Lx Ly p _ hp ((hK.comp hshift).sub (hH.comp hshift))
    hp0 hmass δ (fun u _ => hbound (z-u))

theorem rectIntegral_constant (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (c : ℝ) :
    rectIntegral Lx Ly (fun _ _ => c)=Lx*Ly*c := by
  have hy : (∫ _ in Icc 0 Ly, c)=Ly*c := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hLy,intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
  change (∫ _ in Icc 0 Lx, (∫ _ in Icc 0 Ly, c))=Lx*Ly*c
  rw [hy,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hLx,intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  ring

theorem periodic_convolution_kernel_error_L1 (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K H p : ℝ × ℝ → ℝ) (hK : Continuous K) (hH : Continuous H)
    (hp : Continuous p) (hp0 : ∀ z, 0 ≤ p z)
    (hmass : rectIntegral Lx Ly (fun x y => p (x,y))=1) (δ : ℝ)
    (hbound : ∀ z, |K z-H z| ≤ δ) :
    rectIntegral Lx Ly (fun x y =>
      |periodicSpatialConvolution Lx Ly K p (x,y)-periodicSpatialConvolution Lx Ly H p (x,y)|) ≤ Lx*Ly*δ := by
  have hh := rectIntegral_mono_on Lx Ly
    (fun z => |periodicSpatialConvolution Lx Ly K p z-periodicSpatialConvolution Lx Ly H p z|)
    (fun _ => δ) ((periodicSpatialConvolution_continuous Lx Ly K p hK hp).sub
      (periodicSpatialConvolution_continuous Lx Ly H p hH hp)).abs continuous_const
    (fun z _ => periodic_convolution_uniform_kernel_error Lx Ly K H p hK hH hp hp0 hmass δ hbound z)
  rw [rectIntegral_constant Lx Ly hLx hLy δ] at hh
  exact hh

/-- Actual finite Fourier kernels approximate each continuous periodic
convolution uniformly on the entire class of continuous probability densities. -/
theorem periodic_convolution_polynomial_approximation (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (K : ℝ × ℝ → ℝ) (hK : Continuous K) (hper : PeriodicXY K Lx Ly) (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : (Fin 2 → ℤ) →₀ ℂ, ∀ p : ℝ × ℝ → ℝ, Continuous p → (∀ z, 0 ≤ p z) →
      rectIntegral Lx Ly (fun x y => p (x,y))=1 → ∀ z,
      |periodicSpatialConvolution Lx Ly K p z-fourierSpatialFilter Lx Ly a p z| ≤ δ := by
  obtain ⟨a,ha⟩ := periodic_test_real_polynomial_dense Lx Ly hLx hLy K hK hper δ hδ
  refine ⟨a,?_⟩
  intro p hp hp0 hm z
  rw [fourierSpatialFilter_eq_convolution]
  exact periodic_convolution_uniform_kernel_error Lx Ly K _ p hK
    (realFourierPolynomial_smooth Lx Ly a).continuous hp hp0 hm δ
    (fun u => by simpa only [abs_sub_comm] using (ha u).le) z
end
end LSV
