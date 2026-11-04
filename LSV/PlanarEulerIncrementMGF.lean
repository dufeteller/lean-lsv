import LSV.PlanarEulerCharacteristics
import LSV.PlanarGaussianIncrementMGF

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

theorem PlanarGaussianStep.kernel_projection_mgf_bound (d : PlanarGaussianStep)
    (z v : ℝ × ℝ) (B V r : ℝ)
    (hb : |v.1*(d.meanX z-z.1)+v.2*(d.meanY z-z.2)|≤B)
    (hv : (v.1*d.lowerXX z+v.2*d.lowerYX z)^2+(v.2*d.lowerYY z)^2≤V) :
    (∫⁻y,ENNReal.ofReal (Real.exp (r*(v.1*(y.1-z.1)+v.2*(y.2-z.2))))
      ∂d.kernel z)≤ENNReal.ofReal (Real.exp (|r| * B+r^2*V/2)) := by
  rw [←ofReal_integral_eq_lintegral_ofReal (d.kernel_projection_exp_integrable z v r)
    (ae_of_all _ (fun _=>(Real.exp_pos _).le)),d.kernel_projection_exp]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hb':=mul_le_mul_of_nonneg_left hb (abs_nonneg r)
  have hm:=le_abs_self (r*(v.1*(d.meanX z-z.1)+v.2*(d.meanY z-z.2)))
  rw [abs_mul] at hm
  have hv':=mul_le_mul_of_nonneg_left hv (sq_nonneg r)
  linarith

namespace PlanarCoefficientField

/-- Both coordinate transforms have a uniform bound of the correct
time-step order. Bounds concern increments, so no initial moment is needed. -/
theorem eulerStep_coordinate_mgf_bound (d : PlanarCoefficientField)
    (ε K t h : ℝ) (hε : 0<ε) (hh : 0<h)
    (hbd : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (z v : ℝ × ℝ) (hv : v=(1,0) ∨ v=(0,1)) (r : ℝ) :
    (∫⁻y,ENNReal.ofReal (Real.exp (r*(v.1*(y.1-z.1)+v.2*(y.2-z.2))))
      ∂(d.eulerStep t h).kernel z)≤ENNReal.ofReal (Real.exp (h*K*(|r|+r^2/2))) := by
  have hi (i : Fin 3):=planarCellIntegral_slice_integrable _
    (d.covariance_measurable i) t h K (hbc.mono (fun s hs=>hs i)) z
  have hf:=d.eulerStep_factorization t h ε hh hε z hi (hell.mono (fun s hs=>hs z))
  have hd (i : Fin 2) : |planarCellIntegral (d.drift i) t h z|≤h*K:=
    planarCellIntegral_norm_bound _ t h K hh.le (hbd.mono (fun s hs=>hs i)) z
  have hc (i : Fin 3) : planarCellIntegral (d.covariance i) t h z≤h*K:=
    (le_abs_self _).trans (planarCellIntegral_norm_bound _ t h K hh.le
      (hbc.mono (fun s hs=>hs i)) z)
  have hmean : |v.1*((d.eulerStep t h).meanX z-z.1)+
      v.2*((d.eulerStep t h).meanY z-z.2)|≤h*K := by
    rcases hv with rfl|rfl
    · simpa [eulerStep] using hd 0
    · simpa [eulerStep] using hd 1
  have hvar : (v.1*(d.eulerStep t h).lowerXX z+v.2*(d.eulerStep t h).lowerYX z)^2+
      (v.2*(d.eulerStep t h).lowerYY z)^2≤h*K := by
    rcases hv with rfl|rfl
    · simpa only [Prod.fst,Prod.snd,one_mul,zero_mul,add_zero,zero_pow (by norm_num : 2≠0)]
        using hf.1.le.trans (hc 0)
    · simpa only [Prod.fst,Prod.snd,one_mul,zero_mul,zero_add]
        using hf.2.2.le.trans (hc 2)
  have hm:=(d.eulerStep t h).kernel_projection_mgf_bound z v (h*K) (h*K) r hmean hvar
  convert hm using 1
  congr 2
  ring

/-- Exponential control of weighted increments of the actual Euler law,
derived from bounded Borel fields and their ellipticity, uniformly in the
initial probability. -/
theorem eulerTrajectoryLaw_weighted_coordinate_mgf (d : PlanarCoefficientField)
    (ε K h : ℝ) (hε : 0<ε) (hh : 0<h)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (v : ℝ × ℝ) (hv : v=(1,0) ∨ v=(0,1)) (w : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    (∫⁻z,ENNReal.ofReal (Real.exp (r*planarWeightedIncrement v w n z))
      ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ × ℝ)))≤
      ENNReal.ofReal (Real.exp (∑k∈Finset.range n,h*K*(|r*w k|+(r*w k)^2/2))) := by
  apply planarGaussian_weighted_increment_mgf
    (fun n=>d.eulerStep ((n:ℝ)*h) h) μ₀ v (fun _ r=>h*K*(|r|+r^2/2))
  intro n z r
  exact d.eulerStep_coordinate_mgf_bound ε K ((n:ℝ)*h) h hε hh
    (hbd.filter_mono ae_restrict_le) (hbc.filter_mono ae_restrict_le)
    (hell.filter_mono ae_restrict_le) z v hv r

end PlanarCoefficientField
end
end LSV
