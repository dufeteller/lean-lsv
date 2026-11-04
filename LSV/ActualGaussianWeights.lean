import LSV.ExponentialMomentPassage
import LSV.ActualConditionalPowerMoments

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A continuous extension is used only outside the occupied time interval.
It agrees with the original Riccati profile at every nonnegative time. -/
def factorRiccatiExtension (C η l₀ t : ℝ) : ℝ :=
  factorRiccati C η l₀ (max t 0)

theorem factorRiccatiExtension_continuous (C η l₀ : ℝ) (hC : 0<C) (hl : 0<l₀) :
    Continuous (factorRiccatiExtension C η l₀) := by
  unfold factorRiccatiExtension factorRiccati factorRiccatiDenominator
  apply Continuous.div continuous_const
  · fun_prop
  · intro t
    exact ne_of_gt (factorRiccatiDenominator_positive C η l₀ (max t 0) hC hl (le_max_right _ _))

theorem factorRiccatiExtension_eq (C η l₀ t : ℝ) (ht : 0≤t) :
    factorRiccatiExtension C η l₀ t=factorRiccati C η l₀ t := by
  simp [factorRiccatiExtension,max_eq_left ht]

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

theorem lawOccupation_time_mem (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∀ᵐ w ∂S.lawOccupation hg L, w.1∈Icc 0 g.T := by
  apply Measure.ae_compProd_of_ae_fst _ measurableSet_Icc
  exact ae_restrict_mem measurableSet_Icc

/-- The occupation integral on any closed time slab is the genuine
interval integral of the same law curve, including slabs meeting time zero. -/
theorem lawOccupation_interval_integral (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (F : ℝ × UnitAddTorus (Fin 2) → ℝ)
    (hi : Integrable F (S.lawOccupation hg L)) (a b : ℝ)
    (ha : a∈Icc 0 g.T) (hb : b∈Icc 0 g.T) (hab : a≤b) :
    (∫ w in Icc a b ×ˢ univ, F w ∂S.lawOccupation hg L)=
      ∫ t in a..b, ∫ z, F (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) := by
  have he := Measure.setIntegral_compProd (s:=Icc a b) (t:=univ) measurableSet_Icc MeasurableSet.univ hi.integrableOn
  change (∫ w in Icc a b ×ˢ univ, F w ∂S.lawOccupation hg L)=
    ∫ t in Icc a b, ∫ z in univ, F (t,z)
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T at he
  rw [he]
  simp only [Measure.restrict_univ]
  change (∫ t, (∫ z, F (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))
      ∂((volume.restrict (Icc 0 g.T)).restrict (Icc a b)))=_
  rw [Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (show Icc a b⊆Icc 0 g.T from fun x hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩),
    intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

theorem torusRectangleRepresentative_mem (z : UnitAddTorus (Fin 2)) :
    torusRectangleRepresentative g.initial.Lx g.initial.Ly z∈
      Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly := by
  have hx := (AddCircle.equivIco (1:ℝ) 0 (z 0)).property
  have hy := (AddCircle.equivIco (1:ℝ) 0 (z 1)).property
  simp only [zero_add] at hx hy
  exact ⟨⟨mul_nonneg g.initial.hLx.le hx.1,
    by simpa [torusRectangleRepresentative] using mul_le_mul_of_nonneg_left hx.2.le g.initial.hLx.le⟩,
    ⟨mul_nonneg g.initial.hLy.le hy.1,
    by simpa [torusRectangleRepresentative] using mul_le_mul_of_nonneg_left hy.2.le g.initial.hLy.le⟩⟩

theorem continuous_quotient_law_bounded (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    ∃ K : ℝ, ∀ᵐ w ∂S.lawOccupation hg L,
      |quotientBorelField g.initial.Lx g.initial.Ly F w|≤K := by
  obtain ⟨K,_,hK⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly F hF
  refine ⟨K,?_⟩
  filter_upwards [S.lawOccupation_time_mem hg L] with w hw
  exact hK _ ⟨hw,torusRectangleRepresentative_mem (g:=g) w.2⟩

/-- Continuous physical weights are integrable against the actual law
occupation, by its already proved density transfer and compact support.
There is no Gaussian-moment premise in this lemma. -/
theorem continuous_quotient_law_integrable (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    Integrable (quotientBorelField g.initial.Lx g.initial.Ly F) (S.lawOccupation hg L) := by
  apply (S.quotientField_integrable_iff hg L F hF.measurable).mpr
  have hi := (S.continuous_weight_actual_density_integrable L F hF).mono_measure S.occupationBase_le
  simpa only [mul_comm] using hi

def gaussianSourceA (C η l₀ : ℝ) (χ : ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let l := factorRiccatiExtension C η l₀ w.1
  (-C*l-2*η^2*l^2)*χ w.2.2+
    l*((g.timeEta (w.1,w.2.2))^2*deriv (deriv χ) w.2.2/2+
      g.timeDrift (w.1,w.2.2)*deriv χ w.2.2)

def gaussianSourceB (C η l₀ : ℝ) (χ : ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (factorRiccatiExtension C η l₀ w.1)^2*
    (g.timeEta (w.1,w.2.2))^2*(deriv χ w.2.2)^2/2

/-- Both weights in the exponential Taylor jets are integrable for the
same constructed occupation measure. Fixed-torus bounds may depend on
the torus; their uniformity is not used in dominated convergence. -/
theorem actual_gaussian_source_weights_integrable (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (C η l₀ : ℝ) (hC : 0<C) (hl : 0<l₀)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    Integrable (quotientBorelField g.initial.Lx g.initial.Ly
      (gaussianSourceA (g:=g) C η l₀ χ)) (S.lawOccupation hg L) ∧
    Integrable (quotientBorelField g.initial.Lx g.initial.Ly
      (gaussianSourceB (g:=g) C η l₀ χ)) (S.lawOccupation hg L) := by
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have hlc := factorRiccatiExtension_continuous C η l₀ hC hl
  have he := hg.eta.continuous
  have hb := hg.drift.continuous
  constructor
  · apply S.continuous_quotient_law_integrable hg L
    unfold gaussianSourceA
    fun_prop
  · apply S.continuous_quotient_law_integrable hg L
    unfold gaussianSourceB
    fun_prop

/-- Dominated convergence is now instantiated with the ACTUAL occupation
measure and the two ACTUAL source weights, rather than assumed for them. -/
theorem actual_gaussian_source_taylor_convergence (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (C η l₀ : ℝ) (hC : 0<C) (hl : 0<l₀)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    let ν := S.lawOccupation hg L
    let f := quotientBorelField g.initial.Lx g.initial.Ly
      (fun w => factorRiccatiExtension C η l₀ w.1*χ w.2.2)
    let A := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceA (g:=g) C η l₀ χ)
    let B := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceB (g:=g) C η l₀ χ)
    (∀ n, Integrable (fun w => A w*exponentialPartial (n+1) (f w)+
      B w*exponentialPartial n (f w)) ν) ∧
    Integrable (fun w => (A w+B w)*Real.exp (f w)) ν ∧
    Tendsto (fun n => ∫ w, A w*exponentialPartial (n+1) (f w)+B w*exponentialPartial n (f w) ∂ν)
      atTop (𝓝 (∫ w, (A w+B w)*Real.exp (f w) ∂ν)) := by
  dsimp only
  have hc : Continuous (fun w : ℝ × (ℝ × ℝ) =>
      factorRiccatiExtension C η l₀ w.1*χ w.2.2) :=
    ((factorRiccatiExtension_continuous C η l₀ hC hl).comp continuous_fst).mul
      (hχ.continuous.comp (continuous_snd.comp continuous_snd))
  obtain ⟨R,hR⟩ := S.continuous_quotient_law_bounded hg L _ hc
  obtain ⟨hiA,hiB⟩ := S.actual_gaussian_source_weights_integrable hg L C η l₀ hC hl χ hχ
  exact exponentialPartial_generator_integral_tendsto _ _ _ _ R
    (quotientBorelField_measurable _ _ _ hc.measurable).aestronglyMeasurable hiA hiB hR

/-- The convergence also holds on every time slab. Global integral
convergence alone would not justify this restriction; domination is
applied again to the restricted actual occupation measure. -/
theorem actual_gaussian_source_interval_convergence (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (C η l₀ : ℝ) (hC : 0<C) (hl : 0<l₀)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (a b : ℝ) :
    let ν := S.lawOccupation hg L
    let f := quotientBorelField g.initial.Lx g.initial.Ly
      (fun w => factorRiccatiExtension C η l₀ w.1*χ w.2.2)
    let A := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceA (g:=g) C η l₀ χ)
    let B := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceB (g:=g) C η l₀ χ)
    Tendsto (fun n => ∫ w in Icc a b ×ˢ univ,
      A w*exponentialPartial (n+1) (f w)+B w*exponentialPartial n (f w) ∂ν)
      atTop (𝓝 (∫ w in Icc a b ×ˢ univ, (A w+B w)*Real.exp (f w) ∂ν)) := by
  dsimp only
  have hc : Continuous (fun w : ℝ × (ℝ × ℝ) =>
      factorRiccatiExtension C η l₀ w.1*χ w.2.2) :=
    ((factorRiccatiExtension_continuous C η l₀ hC hl).comp continuous_fst).mul
      (hχ.continuous.comp (continuous_snd.comp continuous_snd))
  obtain ⟨R,hR⟩ := S.continuous_quotient_law_bounded hg L _ hc
  obtain ⟨hiA,hiB⟩ := S.actual_gaussian_source_weights_integrable hg L C η l₀ hC hl χ hχ
  exact (exponentialPartial_generator_integral_tendsto _ _ _ _ R
    (quotientBorelField_measurable _ _ _ hc.measurable).aestronglyMeasurable
    hiA.integrableOn hiB.integrableOn (hR.filter_mono (ae_mono Measure.restrict_le_self))).2.2
end SelectedFiniteDensitySequence
end
end LSV
