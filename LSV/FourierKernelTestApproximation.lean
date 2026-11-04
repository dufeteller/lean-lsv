import LSV.PeriodicTestSmoothing

open MeasureTheory Set
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Kernel approximation against a bounded signed test, with the ACTUAL
Lebesgue area. There is no probability-density assumption on the test. -/
theorem convolution_uniform_kernel_test_error (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K H φ : ℝ × ℝ → ℝ) (hK : Continuous K) (hH : Continuous H) (hφ : Continuous φ)
    (C δ : ℝ) (hC : 0 ≤ C) (hb : ∀ u, |φ u| ≤ C)
    (he : ∀ u, |K u-H u| ≤ δ) (z : ℝ × ℝ) :
    |periodicSpatialConvolution Lx Ly K φ z-periodicSpatialConvolution Lx Ly H φ z| ≤
      Lx*Ly*(C*δ) := by
  let F : ℝ × ℝ → ℝ := fun u => φ u*K (z-u)
  let G : ℝ × ℝ → ℝ := fun u => φ u*H (z-u)
  have hF : Continuous F := hφ.mul (hK.comp (continuous_const.sub continuous_id))
  have hG : Continuous G := hφ.mul (hH.comp (continuous_const.sub continuous_id))
  have hd : rectIntegral Lx Ly (fun x y => F (x,y)-G (x,y)) =
      rectIntegral Lx Ly (fun x y => F (x,y))-rectIntegral Lx Ly (fun x y => G (x,y)) := by
    exact map_sub (rectFunctional Lx Ly) (⟨F,hF⟩ : C(ℝ × ℝ,ℝ)) (⟨G,hG⟩ : C(ℝ × ℝ,ℝ))
  change |rectIntegral Lx Ly (fun x y => F (x,y))-rectIntegral Lx Ly (fun x y => G (x,y))| ≤ _
  rw [← hd]
  have h1 := abs_rectIntegral_le Lx Ly (fun u => F u-G u) (hF.sub hG)
  have h2 := rectIntegral_mono_on Lx Ly (fun u => |F u-G u|) (fun _ => C*δ)
    (hF.sub hG).abs continuous_const (by
      intro u _
      have hh : F u-G u=φ u*(K (z-u)-H (z-u)) := by dsimp [F,G]; ring
      rw [hh,abs_mul]
      exact mul_le_mul (hb u) (he (z-u)) (abs_nonneg _) hC)
  rw [rectIntegral_constant Lx Ly hLx hLy] at h2
  exact h1.trans h2

theorem realFourierPolynomial_periodic (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (a : (Fin 2 → ℤ) →₀ ℂ) : PeriodicXY (realFourierPolynomial Lx Ly a) Lx Ly := by
  have hp (i : (Fin 2 → ℤ) × Bool) := fourierFilterTests_periodic Lx Ly hLx hLy i
  constructor
  · intro y x
    unfold realFourierPolynomial
    apply Finset.sum_congr rfl
    intro i _
    rw [show realFourierMode Lx Ly (i.1 0) (i.1 1) i.2 (x+Lx,y)=
      realFourierMode Lx Ly (i.1 0) (i.1 1) i.2 (x,y) from (hp i).1 y x]
  · intro x y
    unfold realFourierPolynomial
    apply Finset.sum_congr rfl
    intro i _
    rw [show realFourierMode Lx Ly (i.1 0) (i.1 1) i.2 (x,y+Ly)=
      realFourierMode Lx Ly (i.1 0) (i.1 1) i.2 (x,y) from (hp i).2 x y]

/-- One constant bounds all six actual test fields on ALL representatives. -/
theorem spatialTestJet_global_bound (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hp : PeriodicXY φ Lx Ly) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Fin 6, ∀ z, |spatialTestJet φ i z| ≤ C := by
  have h i := continuous_periodic_global_bound Lx Ly hLx hLy (spatialTestJet φ i)
    (spatialTestJet_smooth φ hφ i).continuous (spatialTestJet_periodic Lx Ly φ hφ hp i)
  choose C hC hB using h
  refine ⟨∑ i : Fin 6, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro i z
  exact (hB i z).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))

/-- The SAME finite Fourier kernel approximates all true C2 coordinates of
the smoothed test. Only a uniform C0 approximation of the KERNEL is used. -/
theorem fourier_kernel_test_jet_error (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (K φ : ℝ × ℝ → ℝ) (hK : Continuous K) (hpK : PeriodicXY K Lx Ly)
    (hφ : ContDiff ℝ ∞ φ) (hp : PeriodicXY φ Lx Ly)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ i : Fin 6, ∀ z, |spatialTestJet φ i z| ≤ C)
    (a : (Fin 2 → ℤ) →₀ ℂ) (δ : ℝ)
    (he : ∀ z, |realFourierPolynomial Lx Ly a z-K z| ≤ δ) :
    ∀ i : Fin 6, ∀ z,
      |spatialTestJet (fourierSpatialFilter Lx Ly a φ) i z-
        spatialTestJet (periodicSpatialConvolution Lx Ly K φ) i z| ≤ Lx*Ly*(C*δ) := by
  intro i z
  rw [fourierSpatialFilter_eq_convolution]
  rw [spatialTestJet_periodic_convolution Lx Ly hLx.le hLy.le _ φ
    (realFourierPolynomial_smooth Lx Ly a).continuous (realFourierPolynomial_periodic Lx Ly hLx hLy a) hφ hp i,
    spatialTestJet_periodic_convolution Lx Ly hLx.le hLy.le K φ hK hpK hφ hp i]
  exact convolution_uniform_kernel_test_error Lx Ly hLx.le hLy.le _ K _
    (realFourierPolynomial_smooth Lx Ly a).continuous hK (spatialTestJet_smooth φ hφ i).continuous
    C δ hC (hb i) he z

/-- Effective C2 approximation by actual finite Fourier convolutions. Both
the radius and the Fourier kernel are constructed from the requested tolerance;
no derivative approximation is supplied as an analytic hypothesis. -/
theorem smooth_periodic_test_fourier_jet_approximation (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hp : PeriodicXY φ Lx Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : (Fin 2 → ℤ) →₀ ℂ, ∀ i : Fin 6, ∀ z,
      |spatialTestJet (fourierSpatialFilter Lx Ly a φ) i z-spatialTestJet φ i z| < ε := by
  obtain ⟨B,hB,hSmooth⟩ := smooth_periodic_test_jet_smoothing_bound Lx Ly hLx hLy φ hφ hp
  obtain ⟨C,hC,hBound⟩ := spatialTestJet_global_bound Lx Ly hLx hLy φ hφ hp
  let r := ε/(8*(B+1))
  let δ := ε/(4*(Lx*Ly*C+1))
  have hArea : 0 ≤ Lx*Ly*C := mul_nonneg (mul_nonneg hLx.le hLy.le) hC
  have hr : 0 < r := div_pos hε (by positivity)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hrEq : r*(8*(B+1))=ε := div_mul_cancel₀ ε (by positivity)
  have hδEq : δ*(4*(Lx*Ly*C+1))=ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨a,ha⟩ := periodic_test_real_polynomial_dense Lx Ly hLx hLy
    (periodicProductKernel Lx Ly r) (periodicProductKernel_continuous Lx Ly r)
    (periodicProductKernel_periodic Lx Ly r) δ hδ
  refine ⟨a,?_⟩
  intro i z
  have h1 := fourier_kernel_test_jet_error Lx Ly hLx hLy (periodicProductKernel Lx Ly r) φ
    (periodicProductKernel_continuous Lx Ly r) (periodicProductKernel_periodic Lx Ly r)
    hφ hp C hC hBound a δ (fun z => (ha z).le) i z
  have h2 := hSmooth r hr i z
  have htri := abs_sub_le (spatialTestJet (fourierSpatialFilter Lx Ly a φ) i z)
    (spatialTestJet (periodicSpatialConvolution Lx Ly (periodicProductKernel Lx Ly r) φ) i z)
    (spatialTestJet φ i z)
  have hb : 2*r*B < ε/4 := by nlinarith
  have hc : Lx*Ly*(C*δ) < ε/4 := by nlinarith
  linarith
end
end LSV
