import LSV.PeriodicTestModulus
import LSV.PeriodicSmoothingError

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Uniform (not merely L1) approximation of a smooth periodic test by the
actual positive, normalised, unnormalised-Lebesgue periodic tent kernel. -/
theorem smooth_periodic_test_smoothing_bound (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hp : PeriodicXY φ Lx Ly) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ z : ℝ × ℝ,
      |periodicSpatialConvolution Lx Ly (periodicProductKernel Lx Ly r) φ z-φ z| ≤ 2*r*C := by
  obtain ⟨C,hC,hmod⟩ := smooth_periodic_test_torus_modulus Lx Ly hLx hLy φ hφ hp
  refine ⟨C,hC,?_⟩
  intro r hr z
  let K := periodicProductKernel Lx Ly r
  have hK := periodicProductKernel_continuous Lx Ly r
  have hK0 := periodicProductKernel_nonnegative Lx Ly r hLx hLy
  rw [periodic_convolution_difference Lx Ly hLx.le hLy.le K φ hK hφ.continuous
    (periodicProductKernel_periodic Lx Ly r) hp (periodicProductKernel_integral Lx Ly r hLx hLy) z]
  have hF : Continuous (fun u : ℝ × ℝ => K u*(φ (z-u)-φ z)) :=
    hK.mul ((hφ.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const)
  have hb := abs_rectIntegral_le Lx Ly _ hF
  have hm := rectIntegral_mono_on Lx Ly
    (fun u => |K u*(φ (z-u)-φ z)|) (fun u => (2*r*C)*K u) hF.abs
    (continuous_const.mul hK) (by
      intro u _
      have ht := hmod z (-u)
      have ht' : |φ (z-u)-φ z| ≤ C*(‖(u.1 : AddCircle Lx)‖+‖(u.2 : AddCircle Ly)‖) := by
        rw [show z-u = (z.1-u.1,z.2-u.2) from Prod.ext rfl rfl]
        simpa only [Prod.fst_neg,Prod.snd_neg,AddCircle.coe_neg,norm_neg,sub_eq_add_neg,
          Prod.mk_add_mk,Prod.neg_mk] using ht
      rw [abs_mul,abs_of_nonneg (hK0 u)]
      have h1 := mul_le_mul_of_nonneg_left ht' (hK0 u)
      have h2 := mul_le_mul_of_nonneg_right (periodicProductKernel_norm_weight Lx Ly r hLx hLy hr u) hC
      dsimp [K] at *
      nlinarith)
  rw [rectIntegral_const_mul,periodicProductKernel_integral Lx Ly r hLx hLy,mul_one] at hm
  exact hb.trans hm

/-- Six genuine test coordinates needed by the weak equation. -/
def spatialTestJet (φ : ℝ × ℝ → ℝ) : Fin 6 → ℝ × ℝ → ℝ :=
  ![φ,partialX φ,partialY φ,partialX (partialX φ),partialY (partialX φ),partialY (partialY φ)]

theorem spatialTestJet_smooth (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin 6) :
    ContDiff ℝ ∞ (spatialTestJet φ i) := by
  fin_cases i
  · exact hφ
  · exact smooth_partialX _ hφ
  · exact smooth_partialY _ hφ
  · exact smooth_partialX _ (smooth_partialX _ hφ)
  · exact smooth_partialY _ (smooth_partialX _ hφ)
  · exact smooth_partialY _ (smooth_partialY _ hφ)

theorem spatialTestJet_periodic (Lx Ly : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hp : PeriodicXY φ Lx Ly) (i : Fin 6) :
    PeriodicXY (spatialTestJet φ i) Lx Ly := by
  fin_cases i
  · exact hp
  · exact periodicXY_partialX _ _ _ hφ hp
  · exact periodicXY_partialY _ _ _ hφ hp
  · exact periodicXY_partialX _ _ _ (smooth_partialX _ hφ) (periodicXY_partialX _ _ _ hφ hp)
  · exact periodicXY_partialY _ _ _ (smooth_partialX _ hφ) (periodicXY_partialX _ _ _ hφ hp)
  · exact periodicXY_partialY _ _ _ (smooth_partialY _ hφ) (periodicXY_partialY _ _ _ hφ hp)

/-- Smoothing commutes with the actual fderiv-based first, second and mixed
coordinates of the test, without differentiating the tent kernel. -/
theorem spatialTestJet_periodic_convolution (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K φ : ℝ × ℝ → ℝ) (hK : Continuous K) (hpK : PeriodicXY K Lx Ly)
    (hφ : ContDiff ℝ ∞ φ) (hp : PeriodicXY φ Lx Ly) (i : Fin 6) :
    spatialTestJet (periodicSpatialConvolution Lx Ly K φ) i =
      periodicSpatialConvolution Lx Ly K (spatialTestJet φ i) := by
  have h2 := second_partials_periodicSpatialConvolution Lx Ly hLx hLy K φ hK hpK hφ hp
  fin_cases i
  · rfl
  · exact funext (partialX_periodicSpatialConvolution Lx Ly hLx hLy K φ hK hpK hφ hp)
  · exact funext (partialY_periodicSpatialConvolution Lx Ly hLx hLy K φ hK hpK hφ hp)
  · exact h2.1
  · exact h2.2.1
  · exact h2.2.2

/-- Uniform approximation of all genuine C2 test coordinates at once.
The common constant is constructed BEFORE the radius is chosen. -/
theorem smooth_periodic_test_jet_smoothing_bound (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hp : PeriodicXY φ Lx Ly) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ i : Fin 6, ∀ z : ℝ × ℝ,
      |spatialTestJet (periodicSpatialConvolution Lx Ly (periodicProductKernel Lx Ly r) φ) i z-
        spatialTestJet φ i z| ≤ 2*r*C := by
  have h (i : Fin 6) := smooth_periodic_test_smoothing_bound Lx Ly hLx hLy (spatialTestJet φ i)
    (spatialTestJet_smooth φ hφ i) (spatialTestJet_periodic Lx Ly φ hφ hp i)
  choose C hC hB using h
  refine ⟨∑ i : Fin 6, C i, Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro r hr i z
  rw [spatialTestJet_periodic_convolution Lx Ly hLx.le hLy.le _ φ
    (periodicProductKernel_continuous Lx Ly r) (periodicProductKernel_periodic Lx Ly r) hφ hp i]
  have hb := hB i r hr z
  have hc : C i ≤ ∑ j : Fin 6, C j := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  exact hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))
end
end LSV
