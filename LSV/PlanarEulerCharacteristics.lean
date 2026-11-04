import LSV.PlanarCellIntegralBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- The factorisation of a time-integrated covariance is derived from
the original ellipticity on that cell, not imposed on the Gaussian step. -/
theorem eulerStep_factorization (d : PlanarCoefficientField)
    (t h ε : ℝ) (hh : 0<h) (hε : 0<ε) (z : ℝ × ℝ)
    (hi : ∀i,IntegrableOn (fun s=>d.covariance i (s,z)) (Ioc t (t+h)))
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) :
    ((d.eulerStep t h).lowerXX z)^2=planarCellIntegral (d.covariance 0) t h z ∧
    (d.eulerStep t h).lowerXX z*(d.eulerStep t h).lowerYX z=
      planarCellIntegral (d.covariance 1) t h z ∧
    ((d.eulerStep t h).lowerYX z)^2+((d.eulerStep t h).lowerYY z)^2=
      planarCellIntegral (d.covariance 2) t h z := by
  have hc:=planarCellIntegral_elliptic _ _ _ t h ε hh.le z (hi 0) (hi 1) (hi 2) hell
  have hp:=planar_elliptic_pivots _ _ _ (h*ε) (mul_pos hh hε) hc
  exact planarCholesky_covariance _ _ _ ((mul_pos hh hε).trans_le hp.1)
    ((mul_pos hh hε).le.trans hp.2)

/-- Exact conditional second characteristics of the concrete Euler
kernel, valid for Borel time-dependent coefficients. -/
theorem eulerStep_centered_covariance (d : PlanarCoefficientField)
    (t h ε : ℝ) (hh : 0<h) (hε : 0<ε) (z : ℝ × ℝ)
    (hi : ∀i,IntegrableOn (fun s=>d.covariance i (s,z)) (Ioc t (t+h)))
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) :
    (∫ y,(y.1-(z.1+planarCellIntegral (d.drift 0) t h z))^2
      ∂(d.eulerStep t h).kernel z)=planarCellIntegral (d.covariance 0) t h z ∧
    (∫ y,(y.1-(z.1+planarCellIntegral (d.drift 0) t h z))*
      (y.2-(z.2+planarCellIntegral (d.drift 1) t h z))
      ∂(d.eulerStep t h).kernel z)=planarCellIntegral (d.covariance 1) t h z ∧
    (∫ y,(y.2-(z.2+planarCellIntegral (d.drift 1) t h z))^2
      ∂(d.eulerStep t h).kernel z)=planarCellIntegral (d.covariance 2) t h z := by
  have hf:=d.eulerStep_factorization t h ε hh hε z hi hell
  have hm:=(d.eulerStep t h).kernel_centered_covariance z
  exact ⟨hm.1.trans hf.1,hm.2.1.trans hf.2.1,hm.2.2.trans hf.2.2⟩

/-- A bounded covariance gives the correct order h for EACH squared
diffusion amplitude, including the off-diagonal Cholesky entry. -/
theorem eulerStep_amplitude_squared_bound (d : PlanarCoefficientField)
    (t h ε K : ℝ) (hh : 0<h) (hε : 0<ε)
    (hb : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (z : ℝ × ℝ) :
    ((d.eulerStep t h).lowerXX z)^2≤h*K ∧
    ((d.eulerStep t h).lowerYX z)^2≤h*K ∧
    ((d.eulerStep t h).lowerYY z)^2≤h*K := by
  have hi (i : Fin 3):=planarCellIntegral_slice_integrable _
    (d.covariance_measurable i) t h K (hb.mono (fun s hs=>hs i)) z
  have hf:=d.eulerStep_factorization t h ε hh hε z hi (hell.mono (fun s hs=>hs z))
  have ha:=(le_abs_self (planarCellIntegral (d.covariance 0) t h z)).trans
    (planarCellIntegral_norm_bound _ t h K hh.le (hb.mono (fun s hs=>hs 0)) z)
  have he:=(le_abs_self (planarCellIntegral (d.covariance 2) t h z)).trans
    (planarCellIntegral_norm_bound _ t h K hh.le (hb.mono (fun s hs=>hs 2)) z)
  refine ⟨hf.1.le.trans ha,?_,?_⟩
  · nlinarith [sq_nonneg ((d.eulerStep t h).lowerYY z),hf.2.2]
  · nlinarith [sq_nonneg ((d.eulerStep t h).lowerYX z),hf.2.2]

end PlanarCoefficientField
end
end LSV
