import LSV.WeakTorusRootChain
import LSV.RootWeightedIntegralEstimate
import LSV.ClosedWeakRootChain
import LSV.Classical.WeakEntropyCoercivity

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The exact inverse-factor exponent, including nonintegral beta. -/
theorem factor_square_inverse_power (η β : ℝ) (hη : 0≤η) :
    (η^2)^(-β)=η^(-2*β) := by
  rw [← Real.rpow_natCast η 2,← Real.rpow_mul hη]
  congr 1
  norm_num

namespace ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- The actual weak factor derivative of the root of the SAME density. -/
def factorRootDerivative (rExp : ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  rootGradient (1/rExp) (L.density w) (r.Dy w)

/-- This moment is retained as an integral, not replaced by a coefficient
supremum in the quantitative estimate. -/
def factorRootInverseMoment (_ : S.DissipationRepresentative L) (rExp t : ℝ) : ℝ :=
  ∫ z,L.density (t,z)*(g.timeEta (t,z.2))^(-2*(rExp/(2-rExp)))
    ∂rectangleMeasure g.initial.Lx g.initial.Ly

include r in
theorem factorRootInverse_integrable (hg : g.SmoothFactorTimeProfile) (rExp : ℝ) :
    Integrable (fun w : ℝ × (ℝ × ℝ) =>
      L.density w*((g.timeEta (w.1,w.2.2))^2)^(-(rExp/(2-rExp))))
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) := by
  apply periodicTimeTest_product_integrable _ _ _ _ r.wy.1
  exact ((hg.eta.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).pow 2).rpow_const
    (fun w => Or.inl (pow_ne_zero _ ((g.coeff w.1).peta w.2.2).ne'))

/-- All Lr conclusions and the genuine periodic weak derivative are derived
from the actual represented dissipation. No smoothness of the limiting p,
strict positivity of p, or weak root identity is added as a premise. -/
theorem actual_weak_factor_root (hg : g.SmoothFactorTimeProfile) (rExp : ℝ)
    (hr : 1<rExp) (hr2 : rExp<2) :
    MemLp (fun w => (L.density w)^(1/rExp)) (ENNReal.ofReal rExp)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
    MemLp (r.factorRootDerivative rExp) (ENNReal.ofReal rExp)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
    HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
      (fun w => (L.density w)^(1/rExp)) (r.factorRootDerivative rExp) (0,1) := by
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  have hz := ae_of_all (activeRectMeasure g.T g.initial.Lx g.initial.Ly) r.zy
  have hη : ∀ᵐ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly,
      0<(g.timeEta (w.1,w.2.2))^2 :=
    ae_of_all _ (fun w => sq_pos_of_pos ((g.coeff w.1).peta w.2.2))
  have hb := weighted_rootGradient_integral_estimate L.density r.Dy
    (fun w => (g.timeEta (w.1,w.2.2))^2) rExp hr hr2 hp0 hη hz r.iy
    (r.factorRootInverse_integrable hg rExp)
  have hα := root_exponent_parameters rExp hr hr2
  have hgm : AEStronglyMeasurable (r.factorRootDerivative rExp)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
    ((r.wy.1.aemeasurable.pow_const (1/rExp-1)).aestronglyMeasurable.const_mul (1/rExp)).mul
      r.wy.2.1.aestronglyMeasurable
  have hroot : Integrable (fun w => |(L.density w)^(1/rExp)|^rExp)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) := by
    apply r.wy.1.congr
    filter_upwards [hp0] with w hw
    rw [abs_of_nonneg (Real.rpow_nonneg hw _),← Real.rpow_mul hw,
      div_mul_cancel₀ 1 (show rExp≠0 by linarith),Real.rpow_one]
  exact ⟨memLp_of_integrable_abs_rpow _ rExp (by linarith)
      (r.wy.1.aemeasurable.pow_const (1/rExp)).aestronglyMeasurable hroot,
    memLp_of_integrable_abs_rpow _ rExp (by linarith) hgm hb.1,
    periodic_factor_root_chain g.T g.initial.Lx g.initial.Ly g.initial.hLx g.initial.hLy
      L.density r.Dy (1/rExp) r.wy hp0 hz hα.1 hα.2.1
      (integrable_of_abs_rpow _ rExp hr.le hgm hb.1)⟩

/-- Quantitative estimate on almost every time slice with exactly
beta=r/(2-r) and the actual factor energy. -/
theorem actual_weak_factor_root_slice_estimate (hg : g.SmoothFactorTimeProfile)
    (rExp : ℝ) (hr : 1<rExp) (hr2 : rExp<2) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      Integrable (fun z => |r.factorRootDerivative rExp (t,z)|^rExp)
        (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
      (∫ z,|r.factorRootDerivative rExp (t,z)|^rExp
        ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤
      (1/rExp)^rExp*(r.weakFactorEnergy t)^(rExp/2)*
        (r.factorRootInverseMoment rExp t)^(1-rExp/2) := by
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  filter_upwards [r.iy.prod_right_ae,(r.factorRootInverse_integrable hg rExp).prod_right_ae,
    Measure.ae_ae_of_ae_prod hp0] with t hEt hMt hp
  have hb := weighted_rootGradient_integral_estimate
    (fun z => L.density (t,z)) (fun z => r.Dy (t,z)) (fun z => (g.timeEta (t,z.2))^2)
    rExp hr hr2 hp (ae_of_all _ (fun z => sq_pos_of_pos ((g.coeff t).peta z.2)))
    (ae_of_all _ (fun z => r.zy (t,z))) hEt hMt
  have he : (∫ z,L.density (t,z)*((g.timeEta (t,z.2))^2)^(-(rExp/(2-rExp)))
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)=r.factorRootInverseMoment rExp t := by
    unfold factorRootInverseMoment
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      dsimp only
      exact congrArg (fun a => L.density (t,z)*a)
        (factor_square_inverse_power (g.timeEta (t,z.2)) (rExp/(2-rExp))
          ((g.coeff t).peta z.2).le))
  rw [he] at hb
  exact hb

/-- The quantitative estimate is also valid with the total dissipation
already present in the entropy inequality, for the same r. -/
theorem actual_weak_factor_root_total_estimate (hg : g.SmoothFactorTimeProfile)
    (rExp : ℝ) (hr : 1<rExp) (hr2 : rExp<2) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      (∫ z,|r.factorRootDerivative rExp (t,z)|^rExp
        ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤
      (1/rExp)^rExp*(r.timeEnergy t)^(rExp/2)*
        (r.factorRootInverseMoment rExp t)^(1-rExp/2) := by
  filter_upwards [r.actual_weak_factor_root_slice_estimate hg rExp hr hr2,
    r.actual_weak_factor_energy_le_total hg,
    Measure.ae_ae_of_ae_prod (S.actual_density_active_rect_L1 L).2.1] with t hb hE hp
  apply hb.2.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (integral_nonneg_of_ae (by
    filter_upwards [hp] with z hz
    exact mul_nonneg hz (Real.rpow_nonneg ((g.coeff t).peta z.2).le _))) _)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE.2.1 hE.2.2 (by linarith))
    (Real.rpow_nonneg (by positivity) _)

end ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
end
end LSV
