import LSV.Classical.WholeSpaceUniformGaussianMoment
import LSV.Classical.WholeSpaceGaussianLocalBudgets

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Exact calibration bounds the expected price variance by amax even
though the joint coefficient itself need not be bounded. -/
theorem effectiveVariance_law_norm_le (H : WholeSpaceGeneratorFluxes C) :
    ∀ᵐt∂compactTimeMeasure d.T,
      C.coefficientLawNorm (d.wholeSpaceEffectiveVariance C.density) t≤d.amax := by
  have hmass:=Measure.ae_ae_of_ae_prod H.core.calibrated_mass
  filter_upwards [C.density_slices,C.integrable.prod_right_ae,C.unit_slices,
    H.core.calibrated_integrable.prod_right_ae,H.price_integrable.prod_right_ae,
    hmass,ae_restrict_mem measurableSet_Icc] with t ht hpi hp1 hFi hai hm htT
  let F : ℝ×ℝ→ℝ:=fun z=>Real.exp (d.ell (t,z))*C.density (t,z)/
    d.wholeSpaceConditionalMoment C.density (t,z.1)
  have hF0 (z) : 0≤F z:=div_nonneg (mul_nonneg (Real.exp_pos _).le
    (C.nonnegative (t,z))) (H.core.conditional_positive _).le
  have hFI : Integrable F ((volume:Measure ℝ).prod (volume:Measure ℝ)):=by
    simpa only [←Measure.volume_eq_prod] using hFi
  have hpI : Integrable (fun z=>C.density (t,z))
      ((volume:Measure ℝ).prod (volume:Measure ℝ)):=by
    simpa only [←Measure.volume_eq_prod] using hpi
  have hF1 : (∫z,F z ∂volume)=1 := by
    rw [Measure.volume_eq_prod,integral_prod _ hFI]
    rw [integral_congr_ae hm]
    exact (integral_prod _ hpI).symm.trans hp1
  have haFi : Integrable (fun z=>d.a (t,z.1)*F z) volume:=by
    convert hai using 1
    funext z
    unfold wholeSpacePriceFlux wholeSpaceCompletedFlux F
    ring
  have hcalc : C.coefficientLawNorm (d.wholeSpaceEffectiveVariance C.density) t=
      ∫z,d.a (t,z.1)*F z ∂volume := by
    unfold coefficientLawNorm
    rw [ht,integral_withDensity_ofReal volume (fun z=>C.density (t,z))
      (C.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ (fun z=>C.nonnegative (t,z)))]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp only
    rw [Real.norm_of_nonneg (C.effectiveVariance_positive H (t,z) htT).le]
    unfold wholeSpaceEffectiveVariance F
    ring
  rw [hcalc]
  calc
    _≤∫z,d.amax*F z ∂volume:=integral_mono haFi (hFi.const_mul _)
      (fun z=>mul_le_mul_of_nonneg_right (d.a_bounds t htT z.1).2 (hF0 z))
    _=d.amax:=by rw [integral_const_mul,hF1,mul_one]

/-- The factor diffusion is bounded in the original G0 branch. -/
theorem factorVariance_law_norm_le (t : ℝ) (ht : t∈Icc 0 d.T) :
    C.coefficientLawNorm (fun w=>d.eta (w.1,w.2.2)^2) t≤d.etaMax^2 := by
  calc
    _≤∫z : ℝ×ℝ,d.etaMax^2 ∂(C.law t:Measure (ℝ×ℝ)):=by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _=>norm_nonneg _))
        (integrable_const (d.etaMax^2)) (ae_of_all _ (fun z=>?_))
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (d.eta_bounds t ht z.2).1.le d.etaMax_pos.le).mpr
        (d.eta_bounds t ht z.2).2
    _=d.etaMax^2:=by simp

/-- Polarization of the positive covariance gives a sufficient uniform
mixed moment without requiring any inverse moment or price moment. -/
theorem mixedCovariance_law_norm_le (H : WholeSpaceGeneratorFluxes C) :
    ∀ᵐt∂compactTimeMeasure d.T,
      C.coefficientLawNorm (d.wholeSpaceMixedCovariance C.density) t≤
        (d.amax+d.etaMax^2)/2 := by
  filter_upwards [C.effectiveVariance_law_norm_le H,
    C.generatorCoefficientVector_integrable_slices H,ae_restrict_mem measurableSet_Icc]
    with t hb hi ht
  have he : C.coefficientLawNorm (fun w=>d.eta (w.1,w.2.2)^2) t≤d.etaMax^2:=
    C.factorVariance_law_norm_le t ht
  have hai : Integrable (fun z=>‖d.wholeSpaceEffectiveVariance C.density (t,z)‖)
      (C.law t:Measure (ℝ×ℝ)):=(hi 0).norm
  have hei : Integrable (fun z=>‖d.eta (t,z.2)^2‖)
      (C.law t:Measure (ℝ×ℝ)):=(hi 2).norm
  calc
    _≤∫z,(‖d.wholeSpaceEffectiveVariance C.density (t,z)‖+‖d.eta (t,z.2)^2‖)/2
        ∂(C.law t:Measure (ℝ×ℝ)):=by
      apply integral_mono (hi 1).norm ((hai.add hei).div_const 2)
      intro z
      change ‖d.wholeSpaceMixedCovariance C.density (t,z)‖≤
        (‖d.wholeSpaceEffectiveVariance C.density (t,z)‖+‖d.eta (t,z.2)^2‖)/2
      rw [Real.norm_eq_abs,Real.norm_of_nonneg (C.effectiveVariance_positive H (t,z) ht).le,
        Real.norm_of_nonneg (sq_nonneg _)]
      have hp:=C.covariance_quadratic_nonnegative H (t,z) ht 1 1
      have hn:=C.covariance_quadratic_nonnegative H (t,z) ht 1 (-1)
      apply (abs_le).mpr
      constructor <;> nlinarith
    _=(C.coefficientLawNorm (d.wholeSpaceEffectiveVariance C.density) t+
        C.coefficientLawNorm (fun w=>d.eta (w.1,w.2.2)^2) t)/2:=by
      rw [integral_div,integral_add hai hei]
      rfl
    _≤(d.amax+d.etaMax^2)/2:=by linarith

/-- The original G0 drift has a uniform first moment along the constructed
curve, derived from its actual Gaussian factor moment. -/
theorem drift_law_norm_uniform (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ))) :
    ∃B : ℝ,0≤B ∧ ∀t∈Icc 0 d.T,
      Integrable (fun z=>d.b (t,z.2)) (C.law t:Measure (ℝ×ℝ)) ∧
      C.coefficientLawNorm (fun w=>d.b (w.1,w.2.2)) t≤B := by
  obtain ⟨κ,G,hκ,hG,hg⟩:=C.uniform_factor_gaussian_moment hlampos hi₀
  obtain ⟨A,hA,ha⟩:=d.b_growth κ hκ
  refine ⟨A*G,mul_nonneg hA hG,?_⟩
  intro t ht
  have hm : AEStronglyMeasurable (fun z : ℝ×ℝ=>d.b (t,z.2)) (C.law t:Measure (ℝ×ℝ)):=
    (d.b_measurable.comp (measurable_const.prodMk measurable_snd)).aestronglyMeasurable
  have hi:=Integrable.mono' ((hg t ht).1.const_mul A) hm
    (ae_of_all _ (fun z=>by simpa only [Real.norm_eq_abs] using ha t ht z.2))
  refine ⟨hi,?_⟩
  calc
    _≤∫z,A*Real.exp (κ*z.2^2) ∂(C.law t:Measure (ℝ×ℝ)):=
      integral_mono hi.norm ((hg t ht).1.const_mul A)
        (fun z=>by simpa only [Real.norm_eq_abs] using ha t ht z.2)
    _=A*(∫z,Real.exp (κ*z.2^2) ∂(C.law t:Measure (ℝ×ℝ))):=integral_const_mul _ _
    _≤A*G:=mul_le_mul_of_nonneg_left (hg t ht).2 hA

/-- A common bound for the four ACTUAL coefficient moments. It is specific
to the original G0 construction, not an assertion for arbitrary moment budgets. -/
theorem generatorCoefficient_law_norm_uniform (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ))) :
    ∃M : ℝ,0≤M ∧ ∀ᵐt∂compactTimeMeasure d.T,∀i : Fin 4,
      C.coefficientLawNorm (C.generatorCoefficientVector i) t≤M := by
  obtain ⟨B,hB,hb⟩:=C.drift_law_norm_uniform hlampos hi₀
  have ha0 : 0≤d.amax:=d.amin_pos.le.trans d.amin_le_amax
  refine ⟨d.amax+d.etaMax^2+B,by positivity,?_⟩
  filter_upwards [C.effectiveVariance_law_norm_le H,C.mixedCovariance_law_norm_le H,
    ae_restrict_mem measurableSet_Icc] with t ha hm ht
  intro i
  fin_cases i
  · change C.coefficientLawNorm (d.wholeSpaceEffectiveVariance C.density) t≤_
    linarith [sq_nonneg d.etaMax]
  · change C.coefficientLawNorm (d.wholeSpaceMixedCovariance C.density) t≤_
    linarith [sq_nonneg d.etaMax]
  · change C.coefficientLawNorm (fun w=>d.eta (w.1,w.2.2)^2) t≤_
    linarith [C.factorVariance_law_norm_le t ht]
  · change C.coefficientLawNorm (fun w=>d.b (w.1,w.2.2)) t≤_
    linarith [(hb t ht).2,sq_nonneg d.etaMax]

/-- The explicit sum used as the temporal budget is essentially bounded,
hence square integrable on the finite horizon. -/
theorem generatorLawNormSum_memLp_two (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ))) :
    ∃M : ℝ,0≤M ∧
      (∀ᵐt∂compactTimeMeasure d.T,
        (∑i : Fin 4,C.coefficientLawNorm (C.generatorCoefficientVector i) t)≤M) ∧
      MemLp (fun t=>∑i : Fin 4,C.coefficientLawNorm (C.generatorCoefficientVector i) t)
        2 (compactTimeMeasure d.T) := by
  obtain ⟨B,hB,hb⟩:=C.generatorCoefficient_law_norm_uniform H hlampos hi₀
  have hm : Measurable (fun t=>∑i : Fin 4,C.coefficientLawNorm (C.generatorCoefficientVector i) t):=
    Finset.measurable_sum _ (fun i _=>C.coefficientLawNorm_measurable _
      (C.generatorCoefficientVector_measurable H i))
  have hnorm : ∀ᵐt∂compactTimeMeasure d.T,
      ‖∑i : Fin 4,C.coefficientLawNorm (C.generatorCoefficientVector i) t‖≤4*B := by
    filter_upwards [hb] with t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _=>C.coefficientLawNorm_nonnegative _ t))]
    calc
      _≤∑_i : Fin 4,B:=Finset.sum_le_sum (fun i _=>ht i)
      _=4*B:=by simp
  refine ⟨4*B,by positivity,?_,?_⟩
  · filter_upwards [hnorm] with t ht
    exact (le_abs_self _).trans ht
  · exact (memLp_const (4*B)).mono hm.aestronglyMeasurable (hnorm.mono (fun t ht=>
      ht.trans_eq (Real.norm_of_nonneg (by positivity)).symm))

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
