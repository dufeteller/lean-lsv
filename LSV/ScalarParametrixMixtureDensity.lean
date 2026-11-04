import LSV.ScalarScoreDensityParametrix
import LSV.GaussianInitialMixture

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- The terminal-frozen Gaussian has a uniform terminal L1 budget, which
allows averaging over any initial probability law. -/
theorem scalarTerminalFrozenGaussian_terminal_L1_bound
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi t : ℝ) (ht : 0<t) (hlo : 0<lo)
    (hb : ∀s∈Icc 0 t,∀z,lo≤a (s,z) ∧ a (s,z)≤hi) (x : ℝ) :
    (∫ y,|scalarTerminalFrozenGaussian a 0 t x y|)≤scalarFrozenLeadingBudget lo hi t := by
  have hhi : 0<hi := hlo.trans_le ((hb 0 ⟨le_rfl,ht.le⟩ x).1.trans (hb 0 ⟨le_rfl,ht.le⟩ x).2)
  have hV : 0<4*hi*t := by positivity
  have he (y : ℝ) : gaussianHeatKernel (4*hi*t) (x-y)=
      gaussianPDFReal x (Real.toNNReal (4*hi*t)) y := by
    simp only [gaussianHeatKernel,gaussianPDFReal,Real.coe_toNNReal _ hV.le]
    congr 2
    congr 1
    ring
  have hb' (y : ℝ) : |scalarTerminalFrozenGaussian a 0 t x y|≤
      scalarFrozenLeadingBudget lo hi t*gaussianPDFReal x (Real.toNNReal (4*hi*t)) y := by
    have hh := scalarFrozenSignedKernel_gaussian_bound a ha lo hi t hlo hb 0 t le_rfl ht le_rfl x y
    simpa only [scalarFrozenSignedKernel,gaussianSpaceTimeKernel,gaussianTimeKernel_one,one_mul,sub_zero,he] using hh
  have hG := integrable_gaussianPDFReal x (Real.toNNReal (4*hi*t))
  have hZ := scalarTerminalFrozenGaussian_integrable_terminal a ha lo hi t x ht hlo hb
  have hh := integral_mono_ae hZ.abs (hG.const_mul (scalarFrozenLeadingBudget lo hi t)) (ae_of_all _ hb')
  simpa only [integral_const_mul,integral_gaussianPDFReal_eq_one x
    (ne_of_gt (Real.toNNReal_pos.mpr hV)),mul_one] using hh

/-- Distribution-to-density Duhamel for arbitrary initial probability
laws. All source-law and time-space interchanges are justified by the
Gaussian and defect L1 estimates; no initial moment enters the argument. -/
theorem scalar_density_duhamel_general_initial
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a p : ℝ × ℝ → ℝ) (ha : Measurable a) (hp : Measurable p) (hp0 : ∀z,0≤p z)
    (t lo hi : ℝ) (ht : 0<t) (hlo : 0<lo)
    (hb : ∀s∈Icc 0 t,∀z,lo≤a (s,z) ∧ a (s,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun z=>a (s,z)))
    (hden : ∀s∈Ioc 0 t,volume.withDensity (fun z=>ENNReal.ofReal (p (s,z)))=(q s:Measure ℝ))
    (hpi : Integrable (fun y=>p (t,y)))
    (heq : ∀φ : ℝ → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀u∈Icc 0 t,
      (∫z,φ z ∂(q u:Measure ℝ))=(∫z,φ z ∂(q 0:Measure ℝ))+
        ∫s in 0..u,∫z,a (s,z)/2*(deriv (deriv φ) z-deriv φ z) ∂(q s:Measure ℝ)) :
    ∀ᵐ y,p (t,y)=(∫x,scalarTerminalFrozenGaussian a 0 t x y ∂(q 0:Measure ℝ))+
      signedVolterraAction p (scalarFrozenSignedDefect a) (t,y) := by
  let Z := fun z : ℝ × ℝ=>scalarTerminalFrozenGaussian a 0 t z.1 z.2
  have hZm : Measurable Z := (scalarTerminalFrozenGaussian_joint_measurable a ha).comp
    ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  have hZi (x : ℝ) : Integrable (fun y=>Z (x,y)) :=
    scalarTerminalFrozenGaussian_integrable_terminal a ha lo hi t x ht hlo hb
  have hZb (x : ℝ) : (∫y,|Z (x,y)|)≤scalarFrozenLeadingBudget lo hi t :=
    scalarTerminalFrozenGaussian_terminal_L1_bound a ha lo hi t ht hlo hb x
  let G := fun y=>∫x,Z (x,y) ∂(q 0:Measure ℝ)
  have hG : Integrable G := (scalar_probability_kernel_marginal_L1 (q 0) Z hZm _ hZi hZb).1
  let V := fun y=>∫ s in 0..t,scalarTerminalDefectLaw q a t (s,y)
  have hH := scalarTerminalDefectLaw_integrable q hq a ha t lo hi ht hlo hb K hK
  have hV : Integrable V := by
    simpa only [V,intervalIntegral.integral_of_le ht.le] using hH.integral_prod_right
  have hEq : (fun y=>p (t,y))=ᵐ[volume](fun y=>G y+V y) := by
    apply ae_eq_of_integral_contDiff_smul_eq hpi.locallyIntegrable (hG.add hV).locallyIntegrable
    intro φ hφ hk
    obtain ⟨B,hB⟩ := hφ.continuous.bounded_above_of_compact_support hk
    have hGφ := hG.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have hVφ := hV.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have hHφ : Integrable (fun z : ℝ × ℝ=>φ z.2*scalarTerminalDefectLaw q a t z)
        ((volume.restrict (Ioc 0 t)).prod volume) :=
      hH.bdd_mul (hφ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ (fun z=>hB z.2))
    have hfub : (∫ y,φ y*V y)=∫ s in 0..t,∫ y,φ y*scalarTerminalDefectLaw q a t (s,y) := by
      simp only [V,intervalIntegral.integral_of_le ht.le,← integral_const_mul]
      exact (integral_integral_swap hHφ).symm
    have hinit : (∫y,φ y*G y)=∫x,(∫y,φ y*scalarTerminalFrozenGaussian a 0 t x y) ∂(q 0:Measure ℝ) :=
      scalar_probability_kernel_bounded_pairing (q 0) Z hZm _ hZi hZb φ hφ.continuous.measurable B hB
    simp only [smul_eq_mul,Pi.add_apply,mul_add]
    rw [integral_add hGφ hVφ,hfub,hinit]
    have he := scalar_curve_weak_duhamel_compact q hq a ha t lo hi ht hlo hb K hK heq φ hφ hk
    have hpt : Measurable (fun y=>p (t,y)) := hp.comp (measurable_const.prodMk measurable_id)
    rw [← hden t ⟨ht,le_rfl⟩,integral_withDensity_ofReal _ _ hpt.aemeasurable
      (ae_of_all _ (fun y=>hp0 (t,y)))] at he
    simpa only [mul_comm] using he
  filter_upwards [hEq] with y hy
  exact hy.trans (congrArg (fun v=>G y+v)
    (scalarTerminalDefectLaw_potential_eq_action q a p hp hp0 t y ht hden))

/-- The explicitly constructed density for an arbitrary initial law. -/
def scalarParametrixInitialMixture (a : ℝ × ℝ → ℝ) (μ : ProbabilityMeasure ℝ) : ℝ × ℝ → ℝ :=
  fun w=>∫x,scalarSignedParametrix a ((0,w.1),(x,w.2)) ∂(μ:Measure ℝ)

theorem scalarParametrixInitialMixture_measurable (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (μ : ProbabilityMeasure ℝ) : Measurable (scalarParametrixInitialMixture a μ) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ=>scalarSignedParametrix a ((0,z.1.1),(z.2,z.1.2))) :=
    (scalarSignedParametrix_measurable a ha).comp (by fun_prop)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=(μ:Measure ℝ))).measurable

/-- The mixture of the true signed parametrix represents the same curve
at every positive time, for any initial probability measure. -/
def HasScalarMixedParametrixDensityCurve (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ)
    (T : ℝ) : Prop :=
  ∀t∈Ioc 0 T,
    Integrable (fun y=>scalarParametrixInitialMixture a (q 0) (t,y)) ∧
    (∀ᵐ y,0≤scalarParametrixInitialMixture a (q 0) (t,y)) ∧
    (∫y,scalarParametrixInitialMixture a (q 0) (t,y))=1 ∧
    volume.withDensity (fun y=>ENNReal.ofReal (scalarParametrixInitialMixture a (q 0) (t,y)))=(q t:Measure ℝ)

theorem HasScalarScoreDensityCurve.signedParametrixMixture
    {q : ℝ → ProbabilityMeasure ℝ} {a : ℝ × ℝ → ℝ} {T : ℝ}
    (hcurve : HasScalarScoreDensityCurve q a T) (ha : Measurable a)
    (lo hi : ℝ) (hlo : 0<lo)
    (hb : ∀s∈Icc 0 T,∀z,lo≤a (s,z) ∧ a (s,z)≤hi)
    (K : ℝ≥0) (hK : ∀s∈Icc 0 T,LipschitzWith K (fun z=>a (s,z))) :
    HasScalarMixedParametrixDensityCurve q a T := by
  obtain ⟨p,D,hD,hp,hp0,hpout,hps,hpb⟩ := scalar_score_density_exists_pointwise_envelope q a T hcurve
  obtain ⟨hq,pold,hpold,hpold0,Cold,hCold,hpsold,heq⟩ := hcurve
  let G := scalarFrozenSignedKernel a
  let H := scalarFrozenSignedDefect a
  have hGm : Measurable G := scalarTerminalFrozenGaussian_joint_measurable a ha
  have hHm : Measurable H := scalarTerminalDefect_joint_measurable a ha
  let g := fun w : ℝ × ℝ=>∫x,G ((0,w.1),(x,w.2)) ∂(q 0:Measure ℝ)
  have hduh : ∀t∈Ioc 0 T,∀ᵐ y,p (t,y)=g (t,y)+signedVolterraAction p H (t,y) := by
    intro t ht
    have hKt : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun z=>a (s,z)) :=
      (ae_restrict_mem measurableSet_Icc).mono (fun s hs=>hK s ⟨hs.1,hs.2.trans ht.2⟩)
    exact scalar_density_duhamel_general_initial q hq a p ha hp hp0 t lo hi ht.1 hlo
      (fun s hs z=>hb s ⟨hs.1,hs.2.trans ht.2⟩ z) K hKt
      (fun s hs=>(hps s ⟨hs.1,hs.2.trans ht.2⟩).1) (hps t ht).2.1
      (fun φ hφ hk u hu=>heq φ hφ hk u ⟨hu.1,hu.2.trans ht.2⟩)
  intro t ht
  have hhi : 0<hi := hlo.trans_le ((hb 0 ⟨le_rfl,ht.1.le.trans ht.2⟩ 0).1.trans
    (hb 0 ⟨le_rfl,ht.1.le.trans ht.2⟩ 0).2)
  have hB := scalarFrozenLeadingBudget_nonneg lo hi T
  have hC := scalarFrozenDefectBudget_nonneg lo hi T K
  have hGb := scalarFrozenSignedKernel_gaussian_bound a ha lo hi T hlo hb
  have hHb := scalarFrozenSignedDefect_gaussian_bound a ha lo hi T hlo hb K hK
  have hsum := signedVolterra_solution_hasSum_ae p g H hp hHm T (4*hi) D
    (scalarFrozenDefectBudget lo hi T K) (by positivity) hD.le hC hpb hHb hduh t ht.1 ht.2
  have hid : (fun y=>p (t,y))=ᵐ[volume](fun y=>scalarParametrixInitialMixture a (q 0) (t,y)) := by
    filter_upwards [hsum] with y hy
    have he (n : ℕ) : signedVolterraIterate g H n (t,y)=
        ∫x,signedParabolicPicard G H n ((0,t),(x,y)) ∂(q 0:Measure ℝ) :=
      signedVolterraIterate_initial_average (q 0) G H hGm hHm T (4*hi)
        (scalarFrozenLeadingBudget lo hi T) (scalarFrozenDefectBudget lo hi T K)
        (by positivity) hB hC hGb hHb n t ht y
    have hseries := hy.1
    simp_rw [he] at hseries
    have hiSeries := signedPicardKernel_integral_series (q 0) G H hGm hHm T (4*hi)
      (scalarFrozenLeadingBudget lo hi T) (scalarFrozenDefectBudget lo hi T K)
      (by positivity) hB hC hGb hHb 0 t y le_rfl ht.1 ht.2
    exact hseries.tsum_eq.symm.trans hiSeries.symm
  refine ⟨(hps t ht).2.1.congr hid,?_,?_,?_⟩
  · filter_upwards [hid] with y hy
    rw [← hy]
    exact hp0 (t,y)
  · exact (integral_congr_ae hid).symm.trans (hps t ht).2.2
  · exact (withDensity_congr_ae (hid.fun_comp ENNReal.ofReal)).symm.trans (hps t ht).1

end
end LSV
