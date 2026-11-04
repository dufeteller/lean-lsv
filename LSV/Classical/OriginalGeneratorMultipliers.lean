import LSV.Classical.OriginalWholeSpaceFluxCore

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Inserting the unused factor coordinate preserves the exceptional sets
of the scalar coefficient, including its merely Borel time dependence. -/
theorem price_statement_lift (T : ℝ) (P : ℝ×ℝ→Prop)
    (h : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 T},P z) :
    ∀ᵐ w ∂((compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ))),P (w.1,w.2.1) := by
  have hq:=MeasureTheory.QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id (compactTimeMeasure T)).quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hh : ∀ᵐ z ∂((compactTimeMeasure T).prod (volume : Measure ℝ)),P z := by
    rwa [compactTime_prod_factor_volume]
  exact hq.ae hh

namespace OriginalLSVCoefficientValues

def physicalPriceMultiplier (d : OriginalLSVCoefficientValues) (n : ℕ)
    (w : ℝ×(ℝ×ℝ)) : ℝ :=
  originalLocalVarianceApproximation d.T d.amin n d.a (w.1,w.2.1)

def physicalMixedMultiplier (d : OriginalLSVCoefficientValues) (n : ℕ)
    (w : ℝ×(ℝ×ℝ)) : ℝ :=
  originalCorrelationApproximation d.T n d.rho w*
    originalDiffusionApproximation d.T d.etaMax n d.eta (w.1,w.2.2)*
      Real.sqrt (d.physicalPriceMultiplier n w)

/-- Bounds and convergence of the actual generator multipliers. All
premises are original spatial derivatives; rho_x is not required. -/
theorem physical_generator_multipliers
    (d : OriginalLSVCoefficientValues) (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x))) :
    (∀ n,Measurable (d.physicalPriceMultiplier n)) ∧
    (∀ n w,|d.physicalPriceMultiplier n w|≤d.amax) ∧
    (∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),
      Tendsto (fun n=>d.physicalPriceMultiplier n w) atTop (𝓝 (d.a (w.1,w.2.1)))) ∧
    (∀ n,Measurable (d.physicalMixedMultiplier n)) ∧
    (∀ n w,|d.physicalMixedMultiplier n w|≤d.rhoStar*d.etaMax*Real.sqrt d.amax) ∧
    (∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),
      Tendsto (fun n=>d.physicalMixedMultiplier n w) atTop
        (𝓝 (d.rho w*d.eta (w.1,w.2.2)*Real.sqrt (d.a (w.1,w.2.1))))) := by
  have ha:=originalLocalVarianceApproximation_properties d.T d.amin d.amax K
    d.amin_pos d.amin_le_amax hK d.a D DD d.a_measurable hDm hDDm d.a_bounds hb hsec
  have he:=originalDiffusionApproximation_properties d.T d.etaMax d.etaMax_pos d.eta
    d.eta_measurable d.eta_bounds d.eta_inverse_growth
  have hr:=originalCorrelationApproximation_properties d.T d.rhoStar d.rhoStar_nonneg
    d.rho h.rhoY d.rho_measurable h.rhoY_measurable d.rho_bound h.rhoY_growth h.rhoY_weak
  have ham (n : ℕ) : Measurable (d.physicalPriceMultiplier n) :=
    (ha.1 n).continuous.measurable.comp (measurable_fst.prodMk measurable_snd.fst)
  have hem (n : ℕ) : Measurable (fun w : ℝ×(ℝ×ℝ)=>
      originalDiffusionApproximation d.T d.etaMax n d.eta (w.1,w.2.2)) := (he.1 n).continuous.measurable.comp
    (measurable_fst.prodMk measurable_snd.snd)
  have hat := price_statement_lift d.T _ (ha.2.2.2.2.mono (fun z hz=>hz.1))
  have het := factor_statement_lift d.T _ he.2.2.2.2
  have hrt := hr.2.2.2.2.2.mono (fun z hz=>hz.1)
  rw [←compactTime_prod_volume] at hrt
  refine ⟨ham,?_,hat,?_,?_,?_⟩
  · intro n w
    exact (abs_of_nonneg (d.amin_pos.le.trans (ha.2.2.1 n (w.1,w.2.1)).1)).trans_le
      (ha.2.2.1 n (w.1,w.2.1)).2
  · intro n
    exact (((hr.1 n).continuous.measurable.mul (hem n)).mul (ham n).sqrt)
  · intro n w
    unfold physicalMixedMultiplier
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (he.2.2.1 n (w.1,w.2.2)).1]
    apply mul_le_mul
    · exact mul_le_mul (hr.2.2.2.1 n w) (he.2.2.1 n (w.1,w.2.2)).2
        (he.2.2.1 n (w.1,w.2.2)).1.le d.rhoStar_nonneg
    · exact Real.sqrt_le_sqrt (ha.2.2.1 n (w.1,w.2.1)).2
    · exact Real.sqrt_nonneg _
    · exact mul_nonneg d.rhoStar_nonneg d.etaMax_pos.le
  · filter_upwards [hat,het,hrt] with w ha he hr
    exact (hr.mul he).mul (Real.continuous_sqrt.tendsto _ |>.comp ha)

end OriginalLSVCoefficientValues
end
end LSV
