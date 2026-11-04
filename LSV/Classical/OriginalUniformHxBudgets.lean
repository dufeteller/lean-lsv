import LSV.Classical.CalibratedLogSquareBudget
import LSV.Classical.OriginalConditionalMomentBudgets
import LSV.Classical.ActualEntropyHxTimeLimit
import LSV.Classical.WeakConditionalVarianceBound

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The price-dependent variance source has a common timewise budget.
Its conditional centre is the one computed from the SAME calibrated flux;
there is no bounded-centre or inverse-conditional-mean premise. -/
theorem classical_actual_uniform_Hx_budget (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives) :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,
      let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g,∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂activeTimeMeasure d.T,S.limitEntropyHxSource L t≤C := by
  have hmell (n : ℕ) : Measurable (d.classicalLogField (1,0) n) :=
    ((d.classicalScalarCurve hT n lam hlam.le μ₀).smooth_timeLogX
      (d.classicalScalarCurve_profile hT n lam hlam.le μ₀)).continuous.measurable
  obtain ⟨Be,hBe,hell⟩:=d.classical_actual_uniform_weight_powers_timewise hT lam hlam μ₀ hi₀
    (d.classicalLogField (1,0)) hmell (d.classical_log_growth h).1 4 (by norm_num)
  have hab : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  obtain ⟨Bw,hBw,hcond⟩:=d.classical_actual_uniform_conditional_budgets hT lam hlam μ₀ hi₀
    2 2 2 (by norm_num) hab
  have haMax : 0≤d.amax:=d.amin_pos.le.trans d.amin_le_amax
  refine ⟨d.amax*((Bw+Be)/2),mul_nonneg haMax (by positivity),?_⟩
  intro n
  dsimp only
  intro S L
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  let μ:=volume.restrict (Icc 0 g.initial.Lx)
  let ν:=volume.restrict (Icc 0 g.initial.Ly)
  let μt:=activeTimeMeasure d.T
  have hle : μt.prod (μ.prod ν)≤(volume : Measure ℝ).prod (μ.prod ν) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hip:=(L1.integrable_coeFn L.density).mono_measure hle
  have hp0:=L.nonnegative.filter_mono (ae_mono hle)
  have hiV:=(S.continuous_weight_actual_density_integrable L g.timeV hg.V.continuous).mono_measure hle
  have hpm:=S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have hfinal : Integrable (fun w : ℝ × (ℝ × ℝ)=>S.limitEntropyHxDensity L ((w.1,w.2.1),w.2.2))
      (μt.prod (μ.prod ν)) :=
    ((measurePreserving_prodAssoc μt μ ν).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mp (S.actual_entropyHx_density_L1 hg L).1
  have he : compactTimeMeasure d.T=μt :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm
  have hE:=hell n S L
  rw [he] at hE
  filter_upwards [hE,hcond n S L,hip.prod_right_ae,hiV.prod_right_ae,
    Measure.ae_ae_of_ae_prod hp0,Measure.ae_ae_of_ae_prod hpm,hfinal.prod_right_ae,
    ae_restrict_mem measurableSet_Ioc] with t het hct hpt hVt hp0t hpmt hft ht
  let P:=fun z : ℝ × ℝ=>L.density (t,z)
  let V:=fun z : ℝ × ℝ=>g.timeV (t,z)
  let Q:=fun x : ℝ=>g.q (t,x)
  let ell:=fun z : ℝ × ℝ=>g.timeLogX (t,z)
  let M:=Calibration.conditionalMoment (ν:=ν) P V Q
  let w:=fun z : ℝ × ℝ=>V z/M z.1
  let F:=Calibration.flux (ν:=ν) P V Q
  have hF:=Calibration.integrable_flux_nonnegative_marginal P V Q hpt hp0t
    (ae_of_all _ (fun z _=>(g.coeff t).pV z)) hVt hpmt
  have hellm : AEStronglyMeasurable ell (μ.prod ν) :=
    ((g.smooth_timeLogX hg).continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hfoursq (u : ℝ) : |u|^4=u^4 := by
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs,←pow_mul]
  have hiell : Integrable (fun z=>P z*(ell z)^4) (μ.prod ν) := by
    have hh:=het.1
    change Integrable (fun z=>P z*|ell z|^(4:ℝ)) (μ.prod ν) at hh
    simpa only [Real.rpow_ofNat,hfoursq] using hh
  have hbell : (∫ z,P z*(ell z)^4 ∂μ.prod ν)≤Be := by
    have hh:=het.2
    change (∫ z,P z*|ell z|^(4:ℝ) ∂μ.prod ν)≤Be at hh
    simpa only [Real.rpow_ofNat,hfoursq] using hh
  have hiw : Integrable (fun z=>P z*(w z)^2) (μ.prod ν) := by
    dsimp only at hct
    simpa only [Real.rpow_two,mul_comm] using hct.1
  have hbw : (∫ z,P z*(w z)^2 ∂μ.prod ν)≤Bw := by
    simpa only [Real.rpow_two,mul_comm] using hct.2.2.1
  have hlog:=calibrated_log_square_budget P w F ell hp0t hF.2.2.1
    (ae_of_all _ (fun z=>by dsimp [F,w,Calibration.flux,M]; ring))
    hF.1.aestronglyMeasurable hellm hiw hiell Bw Be hbw hbell
  have hiFirst:=integrable_weighted_score_of_square (μ.prod ν) F ell hF.1 hF.2.2.1 hellm hlog.1
  have hiFirst' : Integrable (fun z=>ell z*F z) (μ.prod ν) := by
    simpa only [mul_comm] using hiFirst
  have hiSecond' : Integrable (fun z=>(ell z)^2*F z) (μ.prod ν) := by
    simpa only [mul_comm] using hlog.1
  have hcoeff : ∀ x,0≤g.a (t,x) ∧ g.a (t,x)≤d.amax := by
    intro x
    have hv:=local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
    have hh:=joinedCoefficientApproximation_bounds n (extendedFactorDiffusion d.T d.amin d.a)
      (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable) d.amin d.amax d.amin
      ⟨le_rfl,d.amin_le_amax⟩ hv t (x-driftTorusRadius n)
    exact ⟨d.amin_pos.le.trans hh.1,hh.2⟩
  have hmean (x : ℝ) : S.limitCovarianceMeanField L (t,x)=
      (∫ y,F (x,y)*ell (x,y) ∂ν)/Q x := by
    rw [S.limitCovarianceMeanField_actual_flux L (t,x)]
    congr 1
  -- The weak conditional variance inequality is applied below to this
  -- exact calibrated flux, with its already established marginal.
  have hfi : Integrable (fun z=>g.a (t,z.1)*(ell z-((∫ y,F (z.1,y)*ell (z.1,y) ∂ν)/Q z.1))^2*F z)
      (μ.prod ν) := by
    convert hft using 1
    funext z
    rw [ClassicalSelectedFiniteDensitySequence.limitEntropyHxDensity,hmean]
    rfl
  have hx:=weak_conditional_centered_square_bound_of_marginal μ ν F ell Q
    (fun x=>g.a (t,x)) d.amax hF.2.2.1 hF.1 hiFirst hiSecond'
    hF.2.1 (ae_of_all _ hcoeff) hfi
  have hsource : S.limitEntropyHxSource L t≤d.amax*(∫ z,(ell z)^2*F z ∂μ.prod ν) := by
    convert hx using 1
    unfold ClassicalSelectedFiniteDensitySequence.limitEntropyHxSource
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by
      simp only [ClassicalSelectedFiniteDensitySequence.limitEntropyHxDensity,hmean]
      rfl)
  exact hsource.trans (mul_le_mul_of_nonneg_left
    (by simpa only [mul_comm] using hlog.2) haMax)

end OriginalLSVCoefficientValues
end
end LSV
