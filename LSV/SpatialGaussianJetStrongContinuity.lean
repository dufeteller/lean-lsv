import LSV.SpatialGaussianJetEnlargement
import LSV.SpatialGaussianStrongContinuity
import LSV.L1VaryingDomination

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- The actual convolution of a probability law with a spatial Gaussian jet. -/
def spatialGaussianLawJet (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ) (i : Fin 6) : ℝ×ℝ→ℝ:=
  spatialWeightedConvolution (μ : Measure (ℝ×ℝ)) (spatialGaussianJet A i) (fun _=>1)

theorem spatialGaussianLawJet_integrable (μ : ProbabilityMeasure (ℝ×ℝ))
    (A : ℝ) (hA : 0<A) (i : Fin 6) : Integrable (spatialGaussianLawJet μ A i) volume := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianJet_uniform_L1_bound A hA
  exact (spatialWeightedConvolution_integrable_norm_le (μ : Measure (ℝ×ℝ)) _ (fun _=>1)
    ((spatialGaussianJet_measurable i).comp (measurable_const.prodMk measurable_id))
    (hb A le_rfl i).1 measurable_const (integrable_const 1)).1

theorem spatialGaussianLawJet_tendsto_pointwise
    (μn : ℕ→ProbabilityMeasure (ℝ×ℝ)) (μ : ProbabilityMeasure (ℝ×ℝ))
    (hn : Tendsto μn atTop (𝓝 μ)) (An : ℕ→ℝ) (A : ℝ)
    (hA : 0<A) (hAn : Tendsto An atTop (𝓝 A)) (i : Fin 6) (z : ℝ×ℝ) :
    Tendsto (fun n=>spatialGaussianLawJet (μn n) (An n) i z) atTop
      (𝓝 (spatialGaussianLawJet μ A i z)) := by
  let clip : ℝ→ℝ:=fun v=>max (A/2) (min (2*A) v)
  have hc : Continuous clip:=by fun_prop
  have hclip (v : ℝ) : clip v∈Icc (A/2) (2*A):=by
    refine ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hclipA : clip A=A:=by dsimp [clip];rw [min_eq_right (by linarith),max_eq_right (by linarith)]
  obtain ⟨B,hB,hb⟩:=spatialGaussianTensor_uniform_C1_bound (A/2) (2*A) (by positivity)
  let f : ℝ×(ℝ×ℝ)→ℝ:=fun w=>spatialGaussianJet (clip w.1) i (z-w.2)
  have hfc : Continuous f:=by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact ((spatialGaussianJet_joint_continuousOn i).continuousAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show 0<clip w.1 from (by positivity : 0<A/2).trans_le (hclip _).1))).comp
      ((hc.continuousAt.comp continuousAt_fst).prodMk (continuousAt_const.sub continuousAt_snd))
  have hfb (w) : ‖f w‖≤B := (hb _ (hclip w.1) _ _ (z-w.2)).1
  let F : (ℝ×(ℝ×ℝ))→ᵇℝ:=BoundedContinuousFunction.mkOfBound ⟨f,hfc⟩ (2*B)
    (fun w v=>by
      change dist (f w) (f v)≤2*B
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hfb w,hfb v]))
  have hp : Tendsto (fun n=>(diracProba (An n)).prod (μn n)) atTop
      (𝓝 ((diracProba A).prod μ)) :=
    ProbabilityMeasure.continuous_prod.tendsto _ |>.comp
      ((continuous_diracProba.tendsto A |>.comp hAn).prodMk_nhds hn)
  have hh:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp F
  have he (ν : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ) :
      (∫w,F w ∂((diracProba v).prod ν : Measure (ℝ×(ℝ×ℝ))))=
        spatialGaussianLawJet ν (clip v) i z := by
    have hi : Integrable f ((Measure.dirac v).prod (ν : Measure (ℝ×ℝ))) :=
      (integrable_const B).mono' hfc.aestronglyMeasurable (ae_of_all _ hfb)
    change (∫w,f w ∂(Measure.dirac v).prod (ν : Measure (ℝ×ℝ)))=_
    rw [integral_prod _ hi,integral_dirac]
    simp only [f,spatialGaussianLawJet,spatialWeightedConvolution,mul_one]
  simp_rw [he,hclipA] at hh
  apply hh.congr'
  have hev := hAn.eventually (Ioo_mem_nhds (by linarith : A/2<A) (by linarith : A<2*A))
  filter_upwards [hev] with n hn
  have hec : clip (An n)=An n:=by
    dsimp [clip]
    rw [min_eq_right hn.2.le,max_eq_right hn.1.le]
  rw [hec]

/-- Real probability convolutions preserve the enlarged-Gaussian majorant. -/
theorem spatialGaussianLawJet_uniform_enlargement (lo : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀(μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ),lo≤A→∀i : Fin 6,∀z,
      |spatialGaussianLawJet μ A i z|≤B*spatialGaussianLawDensity μ (2*A) z := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianJet_uniform_enlargement lo hlo
  refine ⟨B,hB,?_⟩
  intro μ A hA i z
  have hp : 0<A:=hlo.trans_le hA
  obtain ⟨J,hJ,hj⟩:=spatialGaussianTensor_uniform_C1_bound A A hp
  have hji : Integrable (fun y=>spatialGaussianJet A i (z-y)) (μ : Measure (ℝ×ℝ)) :=
    (integrable_const J).mono'
      (((spatialGaussianTensor_contDiff A _ _).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (fun y=>(hj A ⟨le_rfl,le_rfl⟩ _ _ (z-y)).1))
  obtain ⟨Q,hQ,hq⟩:=spatialGaussianKernel_uniform_frechet_bound (2*A) (2*A) (by positivity)
  have hki : Integrable (fun y=>spatialGaussianKernel (2*A) (z-y)) (μ : Measure (ℝ×ℝ)) :=
    (integrable_const Q).mono'
      (((spatialGaussianKernel_contDiff (2*A)).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (fun y=>(hq (2*A) ⟨le_rfl,le_rfl⟩ (z-y)).1))
  change |∫y,spatialGaussianJet A i (z-y)*1 ∂(μ : Measure (ℝ×ℝ))|≤_
  simp only [mul_one]
  calc
    _≤∫y,|spatialGaussianJet A i (z-y)| ∂(μ : Measure (ℝ×ℝ)) := abs_integral_le_integral_abs
    _≤∫y,B*spatialGaussianKernel (2*A) (z-y) ∂(μ : Measure (ℝ×ℝ)) :=
      integral_mono hji.abs (hki.const_mul B) (fun y=>hb A hA i (z-y))
    _=B*spatialGaussianLawDensity μ (2*A) z := by
      rw [integral_const_mul]
      simp only [spatialGaussianLawDensity,spatialGaussianLawWeight,mul_one]

/-- Strong L1 convergence of every spatial jet through order2 under narrow
convergence, with a common positive variance floor. -/
theorem spatialGaussianLawJet_tendsto_L1_of_lower_bound
    (μn : ℕ→ProbabilityMeasure (ℝ×ℝ)) (μ : ProbabilityMeasure (ℝ×ℝ))
    (hn : Tendsto μn atTop (𝓝 μ)) (An : ℕ→ℝ) (A lo : ℝ)
    (hlo : 0<lo) (hA : lo≤A) (hAnlo : ∀n,lo≤An n)
    (hAn : Tendsto An atTop (𝓝 A)) (i : Fin 6) :
    Tendsto (fun n=>∫z,|spatialGaussianLawJet (μn n) (An n) i z-
      spatialGaussianLawJet μ A i z|) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianLawJet_uniform_enlargement lo hlo
  apply L1_tendsto_of_varying_domination volume
    (fun n=>spatialGaussianLawJet (μn n) (An n) i)
    (fun n z=>B*spatialGaussianLawDensity (μn n) (2*An n) z)
    (spatialGaussianLawJet μ A i) (fun z=>B*spatialGaussianLawDensity μ (2*A) z)
    (fun n=>spatialGaussianLawJet_integrable _ _ (hlo.trans_le (hAnlo n)) i)
    (fun n=>(spatialGaussianLawDensity_integrable_mass (μn n) (2*An n) (by positivity [hlo.trans_le (hAnlo n)])).1.const_mul B)
    (spatialGaussianLawJet_integrable _ _ (hlo.trans_le hA) i)
    ((spatialGaussianLawDensity_integrable_mass μ (2*A) (by positivity [hlo.trans_le hA])).1.const_mul B)
    (fun n=>ae_of_all _ (hb (μn n) (An n) (hAnlo n) i))
    (ae_of_all _ (hb μ A hA i))
    (ae_of_all _ (spatialGaussianLawJet_tendsto_pointwise μn μ hn An A (hlo.trans_le hA) hAn i))
  have hh:=spatialGaussianLawDensity_tendsto_L1 μn μ hn (fun n=>2*An n) (2*A)
    (by positivity [hlo.trans_le hA]) (fun n=>by positivity [hlo.trans_le (hAnlo n)]) (hAn.const_mul 2)
  have hz : ∀n,(∫z,|B*spatialGaussianLawDensity (μn n) (2*An n) z-
      B*spatialGaussianLawDensity μ (2*A) z|)=
      B*(∫z,|spatialGaussianLawDensity (μn n) (2*An n) z-
        spatialGaussianLawDensity μ (2*A) z|) := by
    intro n
    simp_rw [←mul_sub,abs_mul,abs_of_nonneg hB,integral_const_mul]
  simp_rw [hz]
  simpa using hh.const_mul B

/-- The positive variance floor needed internally is automatic eventually;
no extra lower-bound assumption is placed on the varying laws. -/
theorem spatialGaussianLawJet_tendsto_L1
    (μn : ℕ→ProbabilityMeasure (ℝ×ℝ)) (μ : ProbabilityMeasure (ℝ×ℝ))
    (hn : Tendsto μn atTop (𝓝 μ)) (An : ℕ→ℝ) (A : ℝ)
    (hA : 0<A) (hAn : Tendsto An atTop (𝓝 A)) (i : Fin 6) :
    Tendsto (fun n=>∫z,|spatialGaussianLawJet (μn n) (An n) i z-
      spatialGaussianLawJet μ A i z|) atTop (𝓝 0) := by
  let Vn:=fun n=>max (A/2) (An n)
  have hv : Tendsto Vn atTop (𝓝 A):=by
    simpa [Vn,max_eq_right (show A/2≤A by linarith)] using
      (tendsto_const_nhds (x:=A/2)).max hAn
  have hh:=spatialGaussianLawJet_tendsto_L1_of_lower_bound μn μ hn Vn A (A/2)
    (by positivity) (by linarith) (fun n=>le_max_left _ _) hv i
  apply hh.congr'
  filter_upwards [hAn.eventually (Ioi_mem_nhds (show A/2<A by linarith))] with n hn
  have he : Vn n=An n:=max_eq_right hn.le
  rw [he]

/-- An actual spatial Gaussian jet as an element of the real L1 space. -/
def spatialGaussianLawJetL1 (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ) (hA : 0<A) (i : Fin 6) :
    Lp ℝ 1 (volume : Measure (ℝ×ℝ)) :=
  (spatialGaussianLawJet_integrable μ A hA i).toL1 (spatialGaussianLawJet μ A i)

theorem spatialGaussianLawJetL1_dist (μ ν : ProbabilityMeasure (ℝ×ℝ))
    (A B : ℝ) (hA : 0<A) (hB : 0<B) (i : Fin 6) :
    dist (spatialGaussianLawJetL1 μ A hA i) (spatialGaussianLawJetL1 ν B hB i)=
      ∫z,|spatialGaussianLawJet μ A i z-spatialGaussianLawJet ν B i z| := by
  have hμ:=spatialGaussianLawJet_integrable μ A hA i
  have hν:=spatialGaussianLawJet_integrable ν B hB i
  rw [dist_eq_norm,spatialGaussianLawJetL1,spatialGaussianLawJetL1,←Integrable.toL1_sub]
  rw [Integrable.norm_toL1_eq_lintegral_enorm,←integral_norm_eq_lintegral_enorm (hμ.sub hν).aestronglyMeasurable]
  rfl

/-- Narrow continuity and a positive continuous smoothing variance give
strong L1 continuity of every true spatial jet through order2. -/
theorem spatialGaussianLawJetL1_continuous {X : Type*} [TopologicalSpace X]
    [SequentialSpace X] (q : X→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (V : X→ℝ) (hV : Continuous V) (hpos : ∀x,0<V x) (i : Fin 6) :
    Continuous (fun x=>spatialGaussianLawJetL1 (q x) (V x) (hpos x) i) := by
  apply SeqContinuous.continuous
  intro xn x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  dsimp only [Function.comp_def]
  simp_rw [spatialGaussianLawJetL1_dist]
  exact spatialGaussianLawJet_tendsto_L1 (fun n=>q (xn n)) (q x)
    (hq.tendsto x |>.comp hx) (fun n=>V (xn n)) (V x) (hpos x)
    (hV.tendsto x |>.comp hx) i

/-- A compact parameter family has a common modulus in the sum of the
six genuine L1 jet distances, i.e. the spatial W2,1 seminorm plus L1.
This includes arbitrary initial probability laws. -/
theorem spatialGaussianLawJets_uniform_L1_modulus {X : Type*}
    [MetricSpace X] [CompactSpace X]
    (q : X→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (V : X→ℝ) (hV : Continuous V) (hpos : ∀x,0<V x) :
    ∀η : ℝ,0<η→∃δ : ℝ,0<δ ∧ ∀s t : X,dist s t<δ→
      (∑i : Fin 6,∫z,|spatialGaussianLawJet (q s) (V s) i z-
        spatialGaussianLawJet (q t) (V t) i z|)<η := by
  have hc : Continuous (fun x i=>spatialGaussianLawJetL1 (q x) (V x) (hpos x) i):=
    continuous_pi (fun i=>spatialGaussianLawJetL1_continuous q hq V hV hpos i)
  have hu:=CompactSpace.uniformContinuous_of_continuous hc
  intro η hη
  obtain ⟨δ,hδ,hd⟩:=Metric.uniformContinuous_iff.mp hu (η/6) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro s t hst
  have hi (i : Fin 6) : (∫z,|spatialGaussianLawJet (q s) (V s) i z-
      spatialGaussianLawJet (q t) (V t) i z|)<η/6 := by
    rw [←spatialGaussianLawJetL1_dist (q s) (q t) (V s) (V t) (hpos s) (hpos t) i]
    exact (dist_le_pi_dist _ _ i).trans_lt (hd hst)
  have hh:=Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun i _=>hi i)
  norm_num at hh
  linarith

end
end LSV
