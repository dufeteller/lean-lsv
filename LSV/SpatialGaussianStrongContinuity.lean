import LSV.SpatialGaussianProbabilityCurve
import LSV.SpatialGaussianCompactLower
import LSV.MollifierApproximation
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Varying both the original law and the positive smoothing variance
preserves pointwise convergence of the actual Gaussian densities. -/
theorem spatialGaussianLawDensity_tendsto_pointwise
    (μn : ℕ→ProbabilityMeasure (ℝ×ℝ)) (μ : ProbabilityMeasure (ℝ×ℝ))
    (hn : Tendsto μn atTop (𝓝 μ)) (An : ℕ→ℝ) (A : ℝ)
    (hA : 0<A) (hAn : Tendsto An atTop (𝓝 A)) (z : ℝ×ℝ) :
    Tendsto (fun n=>spatialGaussianLawDensity (μn n) (An n) z) atTop
      (𝓝 (spatialGaussianLawDensity μ A z)) := by
  let clip : ℝ→ℝ:=fun v=>max (A/2) (min (2*A) v)
  have hc : Continuous clip:=by fun_prop
  have hclip (v : ℝ) : clip v∈Icc (A/2) (2*A):=by
    refine ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hclipA : clip A=A:=by dsimp [clip];rw [min_eq_right (by linarith),max_eq_right (by linarith)]
  obtain ⟨B,hB,hb⟩:=spatialGaussianKernel_uniform_frechet_bound (A/2) (2*A) (by positivity)
  let f : ℝ×(ℝ×ℝ)→ℝ:=fun w=>spatialGaussianKernel (clip w.1) (z-w.2)
  have hfc : Continuous f:=by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (spatialGaussianKernel_joint_continuousOn.continuousAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show 0<clip w.1 from (by positivity : 0<A/2).trans_le (hclip _).1))).comp
      ((hc.continuousAt.comp continuousAt_fst).prodMk (continuousAt_const.sub continuousAt_snd))
  have hfb (w) : ‖f w‖≤B := (hb _ (hclip w.1) (z-w.2)).1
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
        spatialGaussianLawDensity ν (clip v) z := by
    have hi : Integrable f ((Measure.dirac v).prod (ν : Measure (ℝ×ℝ))) :=
      (integrable_const B).mono' hfc.aestronglyMeasurable (ae_of_all _ hfb)
    change (∫w,f w ∂(Measure.dirac v).prod (ν : Measure (ℝ×ℝ)))=_
    rw [integral_prod _ hi,integral_dirac]
    simp only [f,spatialGaussianLawDensity,spatialGaussianLawWeight,mul_one]
  simp_rw [he,hclipA] at hh
  apply hh.congr'
  have hev := hAn.eventually (Ioo_mem_nhds (by linarith : A/2<A) (by linarith : A<2*A))
  filter_upwards [hev] with n hn
  have hec : clip (An n)=An n:=by
    dsimp [clip]
    rw [min_eq_right hn.2.le,max_eq_right hn.1.le]
  rw [hec]

/-- Strong L1 convergence of Gaussian-smoothed densities follows from
narrow convergence and positive variance. No moment or density of the
original probabilities is required. -/
theorem spatialGaussianLawDensity_tendsto_L1
    (μn : ℕ→ProbabilityMeasure (ℝ×ℝ)) (μ : ProbabilityMeasure (ℝ×ℝ))
    (hn : Tendsto μn atTop (𝓝 μ)) (An : ℕ→ℝ) (A : ℝ)
    (hA : 0<A) (hAnpos : ∀n,0<An n) (hAn : Tendsto An atTop (𝓝 A)) :
    Tendsto (fun n=>∫z,|spatialGaussianLawDensity (μn n) (An n) z-
      spatialGaussianLawDensity μ A z|) atTop (𝓝 0) := by
  apply nonnegative_L1_of_mass_convergence
    (fun n z=>spatialGaussianLawDensity (μn n) (An n) z)
    (spatialGaussianLawDensity μ A)
    (fun n=>(spatialGaussianLawDensity_integrable_mass (μn n) (An n) (hAnpos n)).1)
    (spatialGaussianLawDensity_integrable_mass μ A hA).1
    (fun n=>ae_of_all _ (fun z=>(spatialGaussianLawDensity_positive (μn n) (An n) (hAnpos n) z).le))
    (ae_of_all _ (fun z=>(spatialGaussianLawDensity_positive μ A hA z).le))
    (ae_of_all _ (spatialGaussianLawDensity_tendsto_pointwise μn μ hn An A hA hAn))
  have hem (n : ℕ) := (spatialGaussianLawDensity_integrable_mass (μn n) (An n) (hAnpos n)).2
  simp_rw [hem,(spatialGaussianLawDensity_integrable_mass μ A hA).2]
  exact tendsto_const_nhds

/-- The actual smoothed density as an element of the real L1 space. -/
def spatialGaussianLawL1 (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ) (hA : 0<A) :
    Lp ℝ 1 (volume : Measure (ℝ×ℝ)) :=
  (spatialGaussianLawDensity_integrable_mass μ A hA).1.toL1
    (spatialGaussianLawDensity μ A)

theorem spatialGaussianLawL1_dist (μ ν : ProbabilityMeasure (ℝ×ℝ))
    (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    dist (spatialGaussianLawL1 μ A hA) (spatialGaussianLawL1 ν B hB)=
      ∫z,|spatialGaussianLawDensity μ A z-spatialGaussianLawDensity ν B z| := by
  have hμ:=(spatialGaussianLawDensity_integrable_mass μ A hA).1
  have hν:=(spatialGaussianLawDensity_integrable_mass ν B hB).1
  rw [dist_eq_norm,spatialGaussianLawL1,spatialGaussianLawL1,←Integrable.toL1_sub]
  rw [Integrable.norm_toL1_eq_lintegral_enorm,←integral_norm_eq_lintegral_enorm (hμ.sub hν).aestronglyMeasurable]
  rfl

/-- Narrow continuity becomes genuine L1 continuity after any continuous,
strictly positive Gaussian smoothing. The parameter space need not carry
any moment control. -/
theorem spatialGaussianLawL1_continuous {X : Type*} [TopologicalSpace X]
    [SequentialSpace X] (q : X→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (V : X→ℝ) (hV : Continuous V) (hpos : ∀x,0<V x) :
    Continuous (fun x=>spatialGaussianLawL1 (q x) (V x) (hpos x)) := by
  apply SeqContinuous.continuous
  intro xn x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  dsimp only [Function.comp_def]
  simp_rw [spatialGaussianLawL1_dist]
  exact spatialGaussianLawDensity_tendsto_L1 (fun n=>q (xn n)) (q x)
    (hq.tendsto x |>.comp hx) (fun n=>V (xn n)) (V x) (hpos x)
    (fun n=>hpos (xn n)) (hV.tendsto x |>.comp hx)

/-- A compact parameter family has a uniform L1 modulus. In particular,
this applies at time zero to arbitrary initial probability laws. -/
theorem spatialGaussianLawDensity_uniform_L1_modulus {X : Type*}
    [MetricSpace X] [CompactSpace X]
    (q : X→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (V : X→ℝ) (hV : Continuous V) (hpos : ∀x,0<V x) :
    ∀η : ℝ,0<η→∃δ : ℝ,0<δ ∧ ∀s t : X,dist s t<δ→
      (∫z,|spatialGaussianLawDensity (q s) (V s) z-
        spatialGaussianLawDensity (q t) (V t) z|)<η := by
  have hu := CompactSpace.uniformContinuous_of_continuous
    (spatialGaussianLawL1_continuous q hq V hV hpos)
  intro η hη
  obtain ⟨δ,hδ,hd⟩:=Metric.uniformContinuous_iff.mp hu η hη
  refine ⟨δ,hδ,fun s t hst=>?_⟩
  simpa only [spatialGaussianLawL1_dist] using hd hst

end
end LSV
