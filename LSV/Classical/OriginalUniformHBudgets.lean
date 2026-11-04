import LSV.Classical.OriginalSourceDerivativeGrowth
import LSV.Classical.ActualEntropyHTimeLimit

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {F G : ℕ→CoefficientSpace→ℝ}

theorem HasClassicalGrowth.of_bound (B : ℝ) (hB : 0≤B)
    (hb : ∀ n w,|F n w|≤B) : d.HasClassicalGrowth F := by
  intro e he
  refine ⟨B,hB,?_⟩
  intro n t x y ht hx hy
  exact (hb n _).trans (le_mul_of_one_le_right hB (Real.one_le_exp (by positivity)))

theorem HasClassicalGrowth.add (hF : d.HasClassicalGrowth F) (hG : d.HasClassicalGrowth G) :
    d.HasClassicalGrowth (fun n w=>F n w+G n w) := by
  intro e he
  obtain ⟨A,hA,hf⟩:=hF e he
  obtain ⟨B,hB,hg⟩:=hG e he
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro n t x y ht hx hy
  exact (abs_add_le _ _).trans (by simpa only [add_mul] using
    (add_le_add (hf n t x y ht hx hy) (hg n t x y ht hx hy)))

theorem HasClassicalGrowth.sub (hF : d.HasClassicalGrowth F) (hG : d.HasClassicalGrowth G) :
    d.HasClassicalGrowth (fun n w=>F n w-G n w) := by
  intro e he
  obtain ⟨A,hA,hf⟩:=hF e he
  obtain ⟨B,hB,hg⟩:=hG e he
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro n t x y ht hx hy
  exact (abs_sub _ _).trans (by simpa only [add_mul] using
    (add_le_add (hf n t x y ht hx hy) (hg n t x y ht hx hy)))

theorem HasClassicalGrowth.mul (hF : d.HasClassicalGrowth F) (hG : d.HasClassicalGrowth G) :
    d.HasClassicalGrowth (fun n w=>F n w*G n w) := by
  intro e he
  obtain ⟨A,hA,hf⟩:=hF (e/2) (by positivity)
  obtain ⟨B,hB,hg⟩:=hG (e/2) (by positivity)
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro n t x y ht hx hy
  rw [abs_mul]
  calc
    _ ≤ (A*Real.exp ((e/2)*(y-driftTorusRadius n)^2))*
        (B*Real.exp ((e/2)*(y-driftTorusRadius n)^2)) :=
      mul_le_mul (hf n t x y ht hx hy) (hg n t x y ht hx hy)
        (abs_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
    _ = _ := by rw [mul_mul_mul_comm,← Real.exp_add]; congr 2; ring

theorem HasClassicalGrowth.sq (hF : d.HasClassicalGrowth F) :
    d.HasClassicalGrowth (fun n w=>(F n w)^2) := by
  simpa only [Real.rpow_two,sq_abs] using hF.rpow 2 (by norm_num)

def classicalEntropyHField (d : OriginalLSVCoefficientValues) (n : ℕ) (w : CoefficientSpace) : ℝ :=
  let c:=d.rectangleCoefficients n w.1
  (c.rho w.2*deriv c.eta w.2.2+c.eta w.2.2*partialY c.rho w.2+
    c.rho w.2*c.eta w.2.2/2*(partialY c.V w.2/c.V w.2))^2+
    (c.b w.2.2/c.eta w.2.2-deriv c.eta w.2.2)^2

theorem classical_entropyH_growth (d : OriginalLSVCoefficientValues)
    (h : d.ClassicalSourceDerivatives) : d.HasClassicalGrowth d.classicalEntropyHField := by
  let E := fun n (w : CoefficientSpace)=>(d.rectangleCoefficients n w.1).eta w.2.2
  let R := fun n (w : CoefficientSpace)=>(d.rectangleCoefficients n w.1).rho w.2
  have he : d.HasClassicalGrowth E := HasClassicalGrowth.of_bound d.etaMax d.etaMax_pos.le (by
    intro n w
    have hb := (originalDiffusionApproximation_properties d.T d.etaMax d.etaMax_pos d.eta
      d.eta_measurable d.eta_bounds d.eta_inverse_growth).2.2.1 n
      (w.1,w.2.2-driftTorusRadius n)
    change |(d.rectangleCoefficients n w.1).eta w.2.2|≤_
    rw [abs_of_pos ((d.rectangleCoefficients n w.1).peta _),
      (d.rectangleCoefficients_identification n w.1).2.1]
    exact hb.2)
  have hr : d.HasClassicalGrowth R := HasClassicalGrowth.of_bound d.rhoStar d.rhoStar_nonneg (by
    intro n w
    change |(d.rectangleCoefficients n w.1).rho w.2|≤_
    rw [(d.rectangleCoefficients_identification n w.1).2.2.2.2]
    exact d.periodicCoefficients_correlation.2 n w.1 _)
  have hc : d.HasClassicalGrowth (fun (_ : ℕ) (_ : CoefficientSpace)=>(1/2:ℝ)) :=
    HasClassicalGrowth.of_bound (1/2) (by norm_num) (by intros; norm_num)
  have hk := ((hr.mul (d.classical_etaY_growth h)).add (he.mul (d.classical_rhoY_growth h))).add
    (((hr.mul he).mul hc).mul (d.classical_log_growth h).2)
  have hd := (d.classical_drift_growth.mul d.classical_inverse_diffusion_growth).sub
    (d.classical_etaY_growth h)
  convert hk.sq.add hd.sq using 1
  funext n w
  dsimp [classicalEntropyHField,classicalEtaYField,classicalRhoYField,classicalLogField,
    classicalDriftField,classicalInverseDiffusionField,R,E,partialY]
  ring

/-- H is uniformly bounded for the actual approximating solutions, from
the original weak derivative data and the factor Gaussian budget. -/
theorem classical_actual_uniform_H_budget (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives) :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,
      let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g,∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂activeTimeMeasure d.T,S.limitEntropyHSource L t≤C := by
  have hm (n : ℕ) : Measurable (d.classicalEntropyHField n) :=
    ((d.classicalScalarCurve hT n lam hlam.le μ₀).timeEntropyH_continuous
      (d.classicalScalarCurve_profile hT n lam hlam.le μ₀)).measurable
  obtain ⟨C,hC,hb⟩:=d.classical_actual_uniform_weight_powers_timewise hT lam hlam μ₀ hi₀
    d.classicalEntropyHField hm (d.classical_entropyH_growth h) 1 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro n
  dsimp only
  intro S L
  have he : compactTimeMeasure d.T=activeTimeMeasure d.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:= (volume : Measure ℝ))).symm
  have hh:=hb n S L
  rw [he] at hh
  filter_upwards [hh] with t ht
  have hpos (z : ℝ × ℝ) : 0≤d.classicalEntropyHField n (t,z) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  change (∫ z,d.classicalEntropyHField n (t,z)*L.density (t,z)
    ∂rectangleMeasure (d.classicalScalarCurve hT n lam hlam.le μ₀).initial.Lx
      (d.classicalScalarCurve hT n lam hlam.le μ₀).initial.Ly)≤C
  simpa only [Real.rpow_one,abs_of_nonneg (hpos _),mul_comm] using ht.2

end OriginalLSVCoefficientValues
end
end LSV
