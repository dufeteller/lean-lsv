import LSV.FiniteEntropyParametrization

open MeasureTheory Set
namespace LSV
noncomputable section

/-- Elementary relative-entropy lower bound with the unnormalised circle
measure. The log(Ly) shift is retained exactly as in the finite scheme. -/
theorem entropy_pointwise_lower (p Q Ly : ℝ) (hp : 0 < p) (hQ : 0 < Q) (hLy : 0 < Ly) :
    p-Q/Ly ≤ p*Real.log (p/Q)+p*Real.log Ly := by
  have ht : 0 < Ly*(p/Q) := mul_pos hLy (div_pos hp hQ)
  have hi := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ht) hp.le
  have he : p*(1-(Ly*(p/Q))⁻¹) = p-Q/Ly := by
    field_simp
    <;> ring
  rw [he,Real.log_mul (ne_of_gt hLy) (ne_of_gt (div_pos hp hQ))] at hi
  nlinarith

theorem conditional_entropy_lower (Ly : ℝ) (hLy : 0 < Ly) (p : ℝ → ℝ)
    (hp : Continuous p) (hpp : ∀ y, 0 < p y) :
    0 ≤ (∫ y in Icc 0 Ly, p y*Real.log (p y/(∫ t in Icc 0 Ly, p t)))+
      (∫ t in Icc 0 Ly, p t)*Real.log Ly := by
  let Q := ∫ t in Icc 0 Ly, p t
  have hQ : 0 < Q := by
    simpa only [Q,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hLy.le]
      using positive_period_integral p Ly hLy hp hpp
  have hl : Continuous (fun y => Real.log (p y/Q)) :=
    (hp.div_const Q).log (fun y => ne_of_gt (div_pos (hpp y) hQ))
  have hpi : Integrable p (volume.restrict (Icc 0 Ly)) := hp.integrableOn_Icc
  have hpl : Integrable (fun y => p y*Real.log (p y/Q)) (volume.restrict (Icc 0 Ly)) := (hp.mul hl).integrableOn_Icc
  have hconst : Integrable (fun _ : ℝ => Q/Ly) (volume.restrict (Icc 0 Ly)) := integrable_const _
  have hpos := integral_mono (hpi.sub hconst) (hpl.add (hpi.mul_const (Real.log Ly)))
    (fun y => entropy_pointwise_lower (p y) Q Ly (hpp y) hQ hLy)
  change (∫ y in Icc 0 Ly, p y-Q/Ly) ≤ (∫ y in Icc 0 Ly, p y*Real.log (p y/Q)+p y*Real.log Ly) at hpos
  rw [integral_sub hpi hconst,integral_add hpl (hpi.mul_const (Real.log Ly)),integral_mul_const] at hpos
  have hc : (∫ y in Icc 0 Ly, (Q/Ly : ℝ)) = Q := by
    simp only [integral_const,Measure.restrict_apply_univ,measurableSet_Icc,smul_eq_mul,
      Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hLy.le]
    field_simp
    simp [Measure.real,Real.volume_Icc,hLy.le]
  rw [hc] at hpos
  change Q-Q ≤ _ at hpos
  simpa only [sub_self] using hpos

namespace TorusLSVData

def conditionalEntropy (d : TorusLSVData) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)*d.zeta (x,y))
def shiftedConditionalEntropy (d : TorusLSVData) : ℝ :=
  d.conditionalEntropy+(∫ x in Icc 0 d.Lx, d.q x)*Real.log d.Ly

theorem shiftedConditionalEntropy_nonnegative (d : TorusLSVData) :
    0 ≤ d.shiftedConditionalEntropy := by
  have hc : Continuous (fun x =>
      (∫ y in Icc 0 d.Ly, d.p (x,y)*d.zeta (x,y))+d.q x*Real.log d.Ly) :=
    (smooth_marginal _ _ (d.sp.mul d.smooth_zeta)).continuous.add
      (d.smooth_q.continuous.mul_const _)
  have hi : 0 ≤ ∫ x in Icc 0 d.Lx,
      (∫ y in Icc 0 d.Ly, d.p (x,y)*d.zeta (x,y))+d.q x*Real.log d.Ly := by
    apply integral_nonneg
    intro x
    exact conditional_entropy_lower d.Ly d.hLy (fun y => d.p (x,y))
      (d.sp.continuous.comp (continuous_const.prodMk continuous_id)) (fun y => d.pp (x,y))
  have hE : Integrable (fun x => ∫ y in Icc 0 d.Ly, d.p (x,y)*d.zeta (x,y))
      (volume.restrict (Icc 0 d.Lx)) :=
    (smooth_marginal _ _ (d.sp.mul d.smooth_zeta)).continuous.integrableOn_Icc
  have hQ : Integrable (fun x => d.q x*Real.log d.Ly) (volume.restrict (Icc 0 d.Lx)) :=
    (d.smooth_q.continuous.mul_const _).integrableOn_Icc
  rw [integral_add hE hQ,integral_mul_const] at hi
  exact hi
end TorusLSVData
end
end LSV
