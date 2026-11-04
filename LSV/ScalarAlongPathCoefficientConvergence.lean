import LSV.ScalarVarianceReplacement
import LSV.ScalarCoefficientAlmostEverywhereError

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Coefficient approximation error evaluated on one fixed continuous path.
Outside the time horizon both coefficients use the same constant extension. -/
def scalarApproximationAlongPathError (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (d.scalarApproximationData n).scalarVarianceAlongPath hT s z-
    d.scalarVarianceAlongPath hT s z

theorem scalarApproximationAlongPathError_measurable (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) :
    Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) =>
      d.scalarApproximationAlongPathError hT n p.1 p.2) :=
  ((d.scalarApproximationData n).scalarVarianceAlongPath_measurable hT).sub
    (d.scalarVarianceAlongPath_measurable hT)

theorem scalarApproximationAlongPathError_bound (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarApproximationAlongPathError hT n s z|≤2*d.amax := by
  have h := (abs_sub _ _).trans (add_le_add
    ((d.scalarApproximationData n).scalarVarianceAlongPath_abs_bound hT s z)
    (d.scalarVarianceAlongPath_abs_bound hT s z))
  simpa only [scalarApproximationAlongPathError,scalarApproximationData,withScalarVariance,two_mul] using h

/-- Almost-everywhere convergence along every fixed continuous path.
Uniform local spatial error envelopes, rather than spatial a.e. convergence
alone, permit evaluation on a path of arbitrary law. -/
theorem scalarApproximationAlongPathError_ae_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 d.T),
      Tendsto (fun n => d.scalarApproximationAlongPathError hT n s z) atTop (𝓝 0) := by
  obtain ⟨e,-,-,he,hl⟩ := originalLocalVarianceApproximation_ae_spatial_error
    d.T d.amin d.amax K d.amin_pos d.amin_le_amax hK d.a D DD d.a_measurable hD hDD
    d.a_bounds hb hsec hc ‖z‖
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self he,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hl,
    ae_restrict_mem measurableSet_Ioc] with s hes hls hs
  have hstime : s∈Icc 0 d.T := ⟨hs.1.le,hs.2⟩
  apply squeeze_zero_norm (fun n => ?_) hls
  have hp := hes n (z (scalarTimeClamp d.T hT s))
    (by simpa only [Real.norm_eq_abs] using z.norm_coe_le_norm (scalarTimeClamp d.T hT s))
  change |(if s∈Icc 0 d.T then
      originalLocalVarianceApproximation d.T d.amin n d.a (s,z (scalarTimeClamp d.T hT s)) else d.amin)-
      (if s∈Icc 0 d.T then d.a (s,z (scalarTimeClamp d.T hT s)) else d.amin)|≤e n s
  simpa only [ite_eq_left hstime] using hp

/-- The integrated squared coefficient error tends to zero along every
continuous path, independently of any stochastic law or density. -/
theorem scalarApproximation_path_energy_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    Tendsto (fun n => ∫ s in Ioc 0 d.T,(d.scalarApproximationAlongPathError hT n s z)^2)
      atTop (𝓝 0) := by
  have hi (n) := bounded_time_square_integrable d.T (d.scalarApproximationAlongPathError hT n)
    (d.scalarApproximationAlongPathError_measurable hT n) (2*d.amax)
    (d.scalarApproximationAlongPathError_bound hT n) z
  have hl := d.scalarApproximationAlongPathError_ae_tendsto hT D DD K hK hD hDD hb hsec hc z
  have hdom (n s) : ‖(d.scalarApproximationAlongPathError hT n s z)^2‖≤(2*d.amax)^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (d.scalarApproximationAlongPathError_bound hT n s z) 2
  have hh := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioc 0 d.T))
    (F:=fun n s => (d.scalarApproximationAlongPathError hT n s z)^2) (f:=fun _ => (0:ℝ))
    (fun _ => (2*d.amax)^2) (fun n => (hi n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hdom n)) (hl.mono (fun _ h => by simpa using h.pow 2))
  simpa only [integral_zero] using hh

/-- The concrete coefficient error vanishes in time-law L2 on ANY Borel
continuous-path random variable. In particular, no density, initial moment,
or SDE for this path is needed. Compactness of each path range is used before
dominated convergence over the probability space. -/
theorem scalarApproximation_alongPath_energy_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → C(Icc (0:ℝ) d.T,ℝ)) (hY : Measurable Y) :
    Tendsto (fun n => ∫ ω,(∫ s in Ioc 0 d.T,
      ((d.scalarApproximationData n).scalarVarianceAlongPath hT s (Y ω)-
        d.scalarVarianceAlongPath hT s (Y ω))^2) ∂μ) atTop (𝓝 0) := by
  let F := fun n s ω => d.scalarApproximationAlongPathError hT n s (Y ω)
  have hm (n) : Measurable (fun p : ℝ × Ω => F n p.1 p.2) :=
    (d.scalarApproximationAlongPathError_measurable hT n).comp
      (measurable_fst.prodMk (hY.comp measurable_snd))
  have hbound (n s ω) : |F n s ω|≤2*d.amax :=
    d.scalarApproximationAlongPathError_bound hT n s (Y ω)
  have hi (n) := bounded_time_law_square_integrable μ d.T hT (F n) (hm n) (2*d.amax) (hbound n)
  have hh := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n ω => ∫ s in Ioc 0 d.T,(F n s ω)^2) (f:=fun _ => (0:ℝ))
    (fun _ => (2*d.amax)^2*d.T) (fun n => (hi n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (fun ω => by
      have hbnd := bounded_time_square_bounds d.T hT (F n) (hm n) (2*d.amax) (hbound n) ω
      rw [Real.norm_eq_abs,abs_of_nonneg hbnd.1]
      exact hbnd.2))
    (ae_of_all _ (fun ω => d.scalarApproximation_path_energy_tendsto hT D DD K hK hD hDD hb hsec hc (Y ω)))
  simpa only [integral_zero,F,scalarApproximationAlongPathError] using hh

end OriginalLSVCoefficientValues
end
end LSV
