import LSV.PlanarGaussianChain
import LSV.PlanarGaussianMoments
import LSV.PlanarEllipticCholesky

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Auxiliary planar coefficients. No time regularity or boundedness is
built into this interface; localisation supplies the estimates separately. -/
structure PlanarCoefficientField where
  drift : Fin 2 → ℝ × (ℝ × ℝ) → ℝ
  covariance : Fin 3 → ℝ × (ℝ × ℝ) → ℝ
  drift_measurable : ∀ i,Measurable (drift i)
  covariance_measurable : ∀ i,Measurable (covariance i)

/-- Integrating the original Borel coefficient over a time cell avoids
choosing coefficient values at exceptional grid times. -/
def planarCellIntegral (f : ℝ × (ℝ × ℝ) → ℝ) (t h : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ s in Ioc t (t+h),f (s,z)

theorem planarCellIntegral_measurable (f : ℝ × (ℝ × ℝ) → ℝ)
    (hf : Measurable f) (t h : ℝ) : Measurable (planarCellIntegral f t h) :=
  hf.stronglyMeasurable.integral_prod_left'.measurable

theorem planarCellIntegral_congr_ae (f g : ℝ × (ℝ × ℝ) → ℝ) (t h : ℝ)
    (he : ∀ᵐ s ∂volume.restrict (Ioc t (t+h)),∀z,f (s,z)=g (s,z)) :
    planarCellIntegral f t h=planarCellIntegral g t h := by
  funext z
  exact integral_congr_ae (he.mono (fun s hs=>hs z))

namespace PlanarCoefficientField

/-- A genuine Gaussian step whose drift and covariance are integrated
over the whole time cell. The square root is taken AFTER integrating the
covariance; averaging a square root would change its second characteristic. -/
def eulerStep (d : PlanarCoefficientField) (t h : ℝ) : PlanarGaussianStep where
  meanX z := z.1+planarCellIntegral (d.drift 0) t h z
  meanY z := z.2+planarCellIntegral (d.drift 1) t h z
  lowerXX z := planarCholesky
    (planarCellIntegral (d.covariance 0) t h z)
    (planarCellIntegral (d.covariance 1) t h z)
    (planarCellIntegral (d.covariance 2) t h z) 0
  lowerYX z := planarCholesky
    (planarCellIntegral (d.covariance 0) t h z)
    (planarCellIntegral (d.covariance 1) t h z)
    (planarCellIntegral (d.covariance 2) t h z) 1
  lowerYY z := planarCholesky
    (planarCellIntegral (d.covariance 0) t h z)
    (planarCellIntegral (d.covariance 1) t h z)
    (planarCellIntegral (d.covariance 2) t h z) 2
  meanX_measurable := measurable_fst.add
    (planarCellIntegral_measurable _ (d.drift_measurable 0) t h)
  meanY_measurable := measurable_snd.add
    (planarCellIntegral_measurable _ (d.drift_measurable 1) t h)
  lowerXX_measurable := planarCholesky_measurable _ _ _
    (planarCellIntegral_measurable _ (d.covariance_measurable 0) t h)
    (planarCellIntegral_measurable _ (d.covariance_measurable 1) t h)
    (planarCellIntegral_measurable _ (d.covariance_measurable 2) t h) 0
  lowerYX_measurable := planarCholesky_measurable _ _ _
    (planarCellIntegral_measurable _ (d.covariance_measurable 0) t h)
    (planarCellIntegral_measurable _ (d.covariance_measurable 1) t h)
    (planarCellIntegral_measurable _ (d.covariance_measurable 2) t h) 1
  lowerYY_measurable := planarCholesky_measurable _ _ _
    (planarCellIntegral_measurable _ (d.covariance_measurable 0) t h)
    (planarCellIntegral_measurable _ (d.covariance_measurable 1) t h)
    (planarCellIntegral_measurable _ (d.covariance_measurable 2) t h) 2

def eulerTrajectoryLaw (d : PlanarCoefficientField) (h : ℝ)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) : ProbabilityMeasure (ℕ → ℝ × ℝ) :=
  planarGaussianTrajectoryLaw (fun n=>d.eulerStep ((n:ℝ)*h) h) μ₀

theorem eulerTrajectoryLaw_initial (d : PlanarCoefficientField) (h : ℝ)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    (d.eulerTrajectoryLaw h μ₀).map (fun z=>z 0)=μ₀ :=
  planarGaussianMarginal_zero _ μ₀

/-- The first characteristic uses the cell integral of the original drift. -/
theorem eulerStep_mean_increment (d : PlanarCoefficientField) (t h : ℝ) (z : ℝ × ℝ) :
    (∫ y,y.1-z.1 ∂(d.eulerStep t h).kernel z)=planarCellIntegral (d.drift 0) t h z ∧
    (∫ y,y.2-z.2 ∂(d.eulerStep t h).kernel z)=planarCellIntegral (d.drift 1) t h z := by
  simpa only [eulerStep,add_sub_cancel_left] using
    (d.eulerStep t h).kernel_mean_increments z

end PlanarCoefficientField
end
end LSV
