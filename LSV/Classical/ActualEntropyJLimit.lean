import LSV.ActualEntropyJLimit
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualJScalarMultiplier

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

theorem candidate_price_source_identity (g : ClassicalPeriodicScalarCurve)
    (N : ℕ) (hN : 0<N) (i : Fin N) (d : TorusLSVData)
    (ha : d.a=(g.averagedCoeff N hN i).a)
    (hq : d.q=(fun x => g.q (g.time N i.succ,x))) (x : ℝ) :
    (d.coeff x)^2/d.a x=g.priceSourceField N hN i x := by
  have hdq : deriv d.q=(fun x => g.qx (g.time N i.succ,x)) := by
    rw [hq]
    exact funext (fun x => (g.q_slice_derivative _ x).deriv)
  have hs : d.S x=g.endpointScore N i x := by
    dsimp [TorusLSVData.S,endpointScore]; rw [hdq,hq]
  dsimp [TorusLSVData.coeff,priceSourceField]
  rw [ha,hs]
end ClassicalPeriodicScalarCurve

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def entropyJDensity (n : ℕ) (tx : ℝ × ℝ) : ℝ :=
  g.scalarJMultiplier n tx*S.entropyKField n tx

def limitEntropyJDensity (L : S.StrongDensityLimit) (tx : ℝ × ℝ) : ℝ :=
  g.limitScalarJMultiplier tx*S.limitEntropyKField L tx

def entropyJSource (n : ℕ) : ℝ → ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) => ((S.trajectory n).D i.succ).sourceJ)

def limitEntropyJSource (L : S.StrongDensityLimit) (t : ℝ) : ℝ :=
  ∫ x in Icc 0 g.initial.Lx, S.limitEntropyJDensity L (t,x)

theorem entropyKField_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.entropyKField n) (activePriceMeasure g.T g.initial.Lx) := by
  obtain ⟨C,_,hb⟩ := S.sourceMoment_uniform_bound g.timeV hg.V.continuous
  have hM := S.sourceMoment_integrable g.timeV hg.V.continuous n
  have hI := S.sourceMoment_integrable (fun w => (g.timeV w)⁻¹)
    (hg.V.continuous.inv₀ (fun w => ne_of_gt ((g.coeff w.1).pV w.2))) n
  have hp := hI.bdd_mul hM.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb n)
  apply (hp.sub (integrable_const 1)).congr
  filter_upwards [S.entropyKField_actual_moments n] with tx hx
  exact hx.symm

theorem limitScalarJMultiplier_aestronglyMeasurable :
    AEStronglyMeasurable g.limitScalarJMultiplier (activePriceMeasure g.T g.initial.Lx) := by
  have hF := g.smooth_a.continuous.mul g.continuous_q
  exact ae_real_div (((g.density.fluxJet_continuous 1).add hF).pow 2).aestronglyMeasurable
    hF.aestronglyMeasurable

theorem entropyJDensity_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.entropyJDensity n) (activePriceMeasure g.T g.initial.Lx) := by
  obtain ⟨C,_,hb,_⟩ := g.scalarJMultiplier_bounds_tendsto
  exact (S.entropyKField_integrable hg n).bdd_mul (g.scalarJMultiplier_measurable n).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb n)

/-- Full actual J density: the scalar multiplier, including the derivative
of the time-averaged price coefficient, has no extra convergence premise. -/
theorem actual_entropyJ_density_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.limitEntropyJDensity L) (activePriceMeasure g.T g.initial.Lx) ∧
      Tendsto (fun j => ∫ tx,
        |S.entropyJDensity (L.index j) tx-S.limitEntropyJDensity L tx|
        ∂activePriceMeasure g.T g.initial.Lx) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb,ht⟩ := g.scalarJMultiplier_bounds_tendsto
  have hK := S.actual_entropyK_field_L1 hg L
  exact bounded_multiplier_L1 (fun j => S.entropyKField (L.index j))
    (fun j => g.scalarJMultiplier (L.index j)) (S.limitEntropyKField L) g.limitScalarJMultiplier C
    (fun j => S.entropyKField_integrable hg _) hK.1
    (fun j => (g.scalarJMultiplier_measurable _).aestronglyMeasurable)
    limitScalarJMultiplier_aestronglyMeasurable hC (fun j => hb _)
    (ht.mono (fun tx htx => htx.comp L.strict_index.tendsto_atTop)) hK.2

theorem entropyJDensity_on_cell (n : ℕ) (i : Fin (n+1)) (tx : ℝ × ℝ)
    (ht : tx.1 ∈ gridTimeCell (g.tau (n+1)) i) :
    S.entropyJDensity n tx =
      let d := (S.trajectory n).D i.succ
      d.q tx.2*(d.coeff tx.2)^2/d.a tx.2*d.K tx.2 := by
  have ha : ((S.trajectory n).D i.succ).a=(g.averagedCoeff (n+1) (Nat.succ_pos n) i).a := by
    rw [(S.trajectory n).candidate_eq i]; rfl
  have hq : ((S.trajectory n).D i.succ).q=(fun x => g.q (g.time (n+1) i.succ,x)) :=
    ((S.trajectory n).profile i.succ).2.2
  have he := g.candidate_price_source_identity (n+1) (Nat.succ_pos n) i
    ((S.trajectory n).D i.succ) ha hq tx.2
  unfold entropyJDensity ClassicalPeriodicScalarCurve.scalarJMultiplier entropyKField
  simp_rw [finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ ht]
  rw [← he]
  rw [hq]
  ring

theorem entropyJDensity_spatial_integral (n : ℕ) (t : ℝ) :
    (∫ x in Icc 0 g.initial.Lx, S.entropyJDensity n (t,x))=S.entropyJSource n t := by
  by_cases ht : t ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1))
  · obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
    have he (x : ℝ) := S.entropyJDensity_on_cell n i (t,x) hi
    simp_rw [he]
    rw [entropyJSource,finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ hi]
    change _=∫ x in Icc 0 ((S.trajectory n).D i.succ).Lx, _
    rw [(S.trajectory n).profile i.succ |>.1]
    rfl
  · have he : ∀ x, S.entropyJDensity n (t,x)=0 := by
      intro x
      unfold entropyJDensity ClassicalPeriodicScalarCurve.scalarJMultiplier entropyKField
      simp_rw [finiteCellStep_outside _ (g.tau_positive _ (Nat.succ_pos n)).le _ t ht]
      simp
    simp_rw [he]
    rw [entropyJSource,finiteCellStep_outside _ (g.tau_positive _ (Nat.succ_pos n)).le _ t ht,integral_zero]

/-- Exactly the scalar J appearing in the solved finite entropy inequality
converges in L1(time) for the SAME density limit. -/
theorem actual_entropyJ_source_time_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.limitEntropyJSource L) (activeTimeMeasure g.T) ∧
      Tendsto (fun j => ∫ t,
        |S.entropyJSource (L.index j) t-S.limitEntropyJSource L t| ∂activeTimeMeasure g.T)
        atTop (𝓝 0) := by
  have hh := S.actual_entropyJ_density_L1 hg L
  have ht := marginal_L1_tendsto (fun j => S.entropyJDensity (L.index j))
    (S.limitEntropyJDensity L) (fun j => S.entropyJDensity_integrable hg _) hh.1 hh.2
  change Tendsto (fun j => ∫ t,
    |(∫ x in Icc 0 g.initial.Lx, S.entropyJDensity (L.index j) (t,x))-
      (∫ x in Icc 0 g.initial.Lx, S.limitEntropyJDensity L (t,x))| ∂activeTimeMeasure g.T)
      atTop (𝓝 0) at ht
  simp_rw [S.entropyJDensity_spatial_integral] at ht
  exact ⟨hh.1.integral_prod_left,ht⟩
end ClassicalSelectedFiniteDensitySequence

end
end LSV
