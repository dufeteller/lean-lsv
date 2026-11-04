import LSV.ActualScalarEnvelopeIntegrability
import LSV.Classical.FactorScalarBudgetTransfer

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Finite scalar-envelope budget gives genuine JOINT weighted L1
integrability. No joint integrability is supplied as a hypothesis. -/
theorem scalar_envelope_implies_joint_integrability (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (U : ℝ × ℝ → ℝ) (hU : Measurable U) (hU0 : ∀ w, 0 ≤ U w)
    (hb : (∫⁻ t, ∫⁻ z, ENNReal.ofReal (U (t,circleFactorRepresentative g z))
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T) < ⊤) :
    Integrable (fun w => L.density w*U (w.1,w.2.2)) S.occupationBase := by
  have he := S.factorLaw_physical_envelope_transfer hg L (fun w => ENNReal.ofReal (U w)) hU.ennreal_ofReal
  have hp := L.nonnegative.filter_mono (ae_mono S.occupationBase_le)
  have hm : AEStronglyMeasurable (fun w => L.density w*U (w.1,w.2.2)) S.occupationBase :=
    (Lp.stronglyMeasurable L.density).aestronglyMeasurable.mul
      (hU.comp (measurable_fst.prodMk measurable_snd.snd)).aestronglyMeasurable
  have hn : ∀ᵐ w ∂S.occupationBase, 0 ≤ L.density w*U (w.1,w.2.2) :=
    hp.mono (fun w hw => mul_nonneg hw (hU0 _))
  apply (lintegral_ofReal_ne_top_iff_integrable hm hn).mp
  have hi : (∫⁻ w, ENNReal.ofReal (L.density w*U (w.1,w.2.2)) ∂S.occupationBase)=
      ∫⁻ w, ENNReal.ofReal (L.density w)*ENNReal.ofReal (U (w.1,w.2.2)) ∂S.occupationBase := by
    apply lintegral_congr_ae
    filter_upwards [hp] with w hw
    exact ENNReal.ofReal_mul hw
  rw [hi,← he]
  exact hb.ne

/-- The quantitative scalar budget is preserved with EXACTLY the same
constant, not merely converted to qualitative finiteness. -/
theorem scalar_envelope_joint_integral_bound (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (U : ℝ × ℝ → ℝ) (hU : Measurable U) (hU0 : ∀ w, 0 ≤ U w)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : (∫⁻ t, ∫⁻ z, ENNReal.ofReal (U (t,circleFactorRepresentative g z))
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T) ≤ ENNReal.ofReal B) :
    Integrable (fun w => L.density w*U (w.1,w.2.2)) S.occupationBase ∧
      (∫ w, L.density w*U (w.1,w.2.2) ∂S.occupationBase) ≤ B := by
  have hi := S.scalar_envelope_implies_joint_integrability hg L U hU hU0
    (hb.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi,?_⟩
  have hp := L.nonnegative.filter_mono (ae_mono S.occupationBase_le)
  have hn : ∀ᵐ w ∂S.occupationBase, 0 ≤ L.density w*U (w.1,w.2.2) :=
    hp.mono (fun w hw => mul_nonneg hw (hU0 _))
  have he := S.factorLaw_physical_envelope_transfer hg L (fun w => ENNReal.ofReal (U w)) hU.ennreal_ofReal
  have heq : ENNReal.ofReal (∫ w, L.density w*U (w.1,w.2.2) ∂S.occupationBase)=
      ∫⁻ t, ∫⁻ z, ENNReal.ofReal (U (t,circleFactorRepresentative g z))
        ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hn,he]
    apply lintegral_congr_ae
    filter_upwards [hp] with w hw
    exact ENNReal.ofReal_mul hw
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp (heq.trans_le hb)
end ClassicalSelectedFiniteDensitySequence
end
end LSV
