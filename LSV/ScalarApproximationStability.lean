import LSV.ScalarQuantitativeStability
import LSV.ScalarAlongPathCoefficientConvergence
import LSV.ScalarCommonStrongApproximation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Stopping a continuous path at the terminal time does not change it. -/
theorem scalarStoppedPath_terminal {T : ℝ} (hT : 0≤T)
    (z : C(Icc (0:ℝ) T,ℝ)) :
    scalarStoppedPath ⟨T,hT,le_rfl⟩ z=z := by
  ext u
  simp only [scalarStoppedPath_apply,
    min_eq_left (show u≤⟨T,hT,le_rfl⟩ from u.2.2)]

namespace OriginalLSVCoefficientValues

/-- Actual continuous-path L2 convergence of the concrete smooth scalar
approximations. Only the differences of the initial variables need be in
L2; the original initial law need not have any position moment. -/
theorem scalarApproximation_strong_L2_convergence
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ)
    (Xn : ℕ → Ω → C(Icc (0:ℝ) d.T,ℝ)) (Y : Ω → C(Icc (0:ℝ) d.T,ℝ))
    (hXn : ∀ n,(d.scalarApproximationData n).IsScalarItoSolution hT.le μ ℱ W (Xn n))
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0n : ∀ n,MemLp (fun ω => Xn n ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩) 2 μ)
    (h0lim : Tendsto (fun n => ∫ ω,
      (Xn n ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)^2 ∂μ) atTop (𝓝 0)) :
    (∀ n,Integrable (fun ω => ‖Xn n ω-Y ω‖^2) μ) ∧
      Tendsto (fun n => ∫ ω,‖Xn n ω-Y ω‖^2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := d.scalarApproximation_common_extended_lipschitz D DD K hK hD hDD hb hsec
  let E : ℕ → ℝ := fun n => ∫ ω,(∫ s in Ioc 0 d.T,
    ((d.scalarApproximationData n).scalarVarianceAlongPath hT.le s (Y ω)-
      d.scalarVarianceAlongPath hT.le s (Y ω))^2) ∂μ
  have hE : Tendsto E atTop (𝓝 0) :=
    d.scalarApproximation_alongPath_energy_tendsto hT.le D DD K hK hD hDD hb hsec hc μ Y hY.measurable
  have hbound (n : ℕ) : Integrable (fun ω => ‖Xn n ω-Y ω‖^2) μ ∧
      (∫ ω,‖Xn n ω-Y ω‖^2 ∂μ)≤
        (3*(∫ ω,(Xn n ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)^2 ∂μ)+
          d.scalarStabilityConstant*E n)*Real.exp ((d.scalarStabilityConstant*(L:ℝ)^2)*d.T) := by
    have hh := scalarSDE_quantitative_stability (d:=d) (hT:=hT)
      (a':=originalLocalVarianceApproximation d.T d.amin n d.a)
      (ham:=(d.scalarApproximation_smooth n).continuous.measurable)
      (hab:=fun t _ x => d.scalarApproximation_bounds n (t,x))
      (hXn n) hY hW hQ hW2 (h0n n) L (hL n) ⟨d.T,hT.le,le_rfl⟩
    simpa only [scalarStoppedPath_terminal hT.le,scalarVarianceMismatchEnergy,
      scalarApproximationData,E] using hh
  refine ⟨fun n => (hbound n).1,?_⟩
  have hlim := ((h0lim.const_mul 3).add (hE.const_mul d.scalarStabilityConstant)).mul_const
    (Real.exp ((d.scalarStabilityConstant*(L:ℝ)^2)*d.T))
  apply squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => (hbound n).2)
  simpa only [mul_zero,add_zero,zero_mul] using hlim

/-- Construct the original scalar diffusion and its smooth coefficient
approximations on the same prescribed Brownian space, and prove uniform-path
L2 convergence. The additional premise is solely convergence in L2 of the
coupled initial differences; no initial position moment is imposed. -/
theorem scalar_exists_convergent_strong_approximations
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) (μ₀n : ℕ → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → ℝ) (ξn : ℕ → Ω → ℝ)
    (hξ : Measurable[ℱ ⟨0,le_rfl,hT.le⟩] ξ)
    (hξn : ∀ n,Measurable[ℱ ⟨0,le_rfl,hT.le⟩] (ξn n))
    (hξlaw : HasLaw ξ (μ₀:Measure ℝ) ν)
    (hξnlaw : ∀ n,HasLaw (ξn n) (μ₀n n:Measure ℝ) ν)
    (V : Icc (0:ℝ) d.T → Ω → ℝ) (hV : FiniteHorizonBrownian d.T hT.le ν ℱ V)
    (hinit : ∀ n,MemLp (fun ω => ξn n ω-ξ ω) 2 ν)
    (hinitlim : Tendsto (fun n => ∫ ω,(ξn n ω-ξ ω)^2 ∂ν) atTop (𝓝 0)) :
    ∃ (X : Ω → C(Icc (0:ℝ) d.T,ℝ))
      (Xn : ℕ → Ω → C(Icc (0:ℝ) d.T,ℝ)),
      FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν ℱ) V ∧
      d.IsScalarItoSolution hT.le ν (relativeCompletedFiltration ν ℱ) V X ∧
      (∀ n,(d.scalarApproximationData n).IsScalarItoSolution hT.le ν
        (relativeCompletedFiltration ν ℱ) V (Xn n)) ∧
      (∀ᵐ ω ∂ν,X ω ⟨0,le_rfl,hT.le⟩=ξ ω) ∧
      (∀ᵐ ω ∂ν,∀ n,Xn n ω ⟨0,le_rfl,hT.le⟩=ξn n ω) ∧
      (∀ n,Integrable (fun ω => ‖Xn n ω-X ω‖^2) ν) ∧
      Tendsto (fun n => ∫ ω,‖Xn n ω-X ω‖^2 ∂ν) atTop (𝓝 0) := by
  obtain ⟨X,Xn,hVB,hX,hXn,hX0,hXn0⟩ :=
    d.scalar_exists_common_strong_approximations hT D DD K hK hD hDD hb hsec hc
      μ₀ μ₀n ν ℱ ξ ξn hξ hξn hξlaw hξnlaw V hV
  have he (n : ℕ) : (fun ω => Xn n ω ⟨0,le_rfl,hT.le⟩-X ω ⟨0,le_rfl,hT.le⟩)
      =ᵐ[ν] (fun ω => ξn n ω-ξ ω) := by
    filter_upwards [hX0,hXn0] with ω hx hn
    rw [hn n,hx]
  have h0 (n : ℕ) : MemLp
      (fun ω => Xn n ω ⟨0,le_rfl,hT.le⟩-X ω ⟨0,le_rfl,hT.le⟩) 2 ν :=
    MemLp.ae_eq (he n).symm (hinit n)
  have hi (n : ℕ) : (∫ ω,(Xn n ω ⟨0,le_rfl,hT.le⟩-X ω ⟨0,le_rfl,hT.le⟩)^2 ∂ν)=
      ∫ ω,(ξn n ω-ξ ω)^2 ∂ν :=
    integral_congr_ae ((he n).fun_comp (fun x : ℝ => x^2))
  have h0lim : Tendsto
      (fun n => ∫ ω,(Xn n ω ⟨0,le_rfl,hT.le⟩-X ω ⟨0,le_rfl,hT.le⟩)^2 ∂ν)
      atTop (𝓝 0) := by
    simpa only [hi] using hinitlim
  have hconv := d.scalarApproximation_strong_L2_convergence hT D DD K hK hD hDD hb hsec hc
    ν (relativeCompletedFiltration ν ℱ) V Xn X hXn hX
    hVB.martingale hVB.square_martingale hVB.memLp_two h0 h0lim
  exact ⟨X,Xn,hVB,hX,hXn,hX0,hXn0,hconv⟩

/-- In particular, coefficient smoothing with the original initial variable
produces a convergent strong approximation for an arbitrary initial law.
There is no moment premise at all in this specialization. -/
theorem scalar_exists_sameInitial_convergent_strong_approximations
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → ℝ) (hξ : Measurable[ℱ ⟨0,le_rfl,hT.le⟩] ξ)
    (hξlaw : HasLaw ξ (μ₀:Measure ℝ) ν)
    (V : Icc (0:ℝ) d.T → Ω → ℝ) (hV : FiniteHorizonBrownian d.T hT.le ν ℱ V) :
    ∃ (X : Ω → C(Icc (0:ℝ) d.T,ℝ))
      (Xn : ℕ → Ω → C(Icc (0:ℝ) d.T,ℝ)),
      FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν ℱ) V ∧
      d.IsScalarItoSolution hT.le ν (relativeCompletedFiltration ν ℱ) V X ∧
      (∀ n,(d.scalarApproximationData n).IsScalarItoSolution hT.le ν
        (relativeCompletedFiltration ν ℱ) V (Xn n)) ∧
      (∀ᵐ ω ∂ν,X ω ⟨0,le_rfl,hT.le⟩=ξ ω) ∧
      (∀ᵐ ω ∂ν,∀ n,Xn n ω ⟨0,le_rfl,hT.le⟩=ξ ω) ∧
      (∀ n,Integrable (fun ω => ‖Xn n ω-X ω‖^2) ν) ∧
      Tendsto (fun n => ∫ ω,‖Xn n ω-X ω‖^2 ∂ν) atTop (𝓝 0) := by
  apply d.scalar_exists_convergent_strong_approximations hT D DD K hK hD hDD hb hsec hc
    μ₀ (fun _ => μ₀) ν ℱ ξ (fun _ => ξ) hξ (fun _ => hξ) hξlaw (fun _ => hξlaw) V hV
  · intro n
    simpa only [sub_self] using (memLp_const (0:ℝ) : MemLp (fun _ : Ω => (0:ℝ)) 2 ν)
  · simpa only [sub_self,zero_pow (by norm_num : 2≠0),integral_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

end OriginalLSVCoefficientValues
end
end LSV
