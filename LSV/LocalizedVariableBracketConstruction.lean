import LSV.LocalizedVariableBracketMeasure
import LSV.LocalizedVariableBracketDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Completion by actual stochastic sums in the energy induced by the
absolutely continuous quadratic compensator. The time-dependent random weight
is part of the convergence, not replaced by an assumed integral process. -/
structure IsUniformGridBracketDensityItoIntegral
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (θ F : ℝ→Ω→ℝ)
    (J : Icc (0:ℝ) d.T→Ω→ℝ) : Prop where
  integrand_measurable : Measurable (fun w:ℝ×Ω=>F w.1 w.2)
  integrand_bounded : ∃C:ℝ,∀s ω,|F s ω|≤C
  integral_memLp : ∀t,MemLp (J t) 2 μ
  approximation : ∃(H : ℕ→ℕ→Ω→ℝ) (C : ℕ→ℝ),
    (∀n,0≤C n) ∧
    (∀n k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT n k)] (H n k)) ∧
    (∀n k ω,|H n k ω|≤C n) ∧
    Tendsto (fun n=>∫ω,(∫s in Ioc 0 d.T,
      (d.uniformStepField n (H n) s ω-F s ω)^2*θ s ω) ∂μ) atTop (𝓝 0) ∧
    (∀t,Tendsto (fun n=>∫ω,
      (elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n) (H n) (n+1) t ω-J t ω)^2 ∂μ)
      atTop (𝓝 0))

/-- Construction of the bounded Itô integral directly from convergent
predictable step fields. The terminal stochastic integral and its convergence
are outputs, not hypotheses. -/
theorem exists_uniformGridBracketDensityItoIntegral_of_step_energy_and_limits
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (θ : ℝ→Ω→ℝ) (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (H : ℕ → ℕ → Ω → ℝ) (C : ℕ → ℝ) (hC : ∀n,0≤C n)
    (hHa : ∀n k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H n k))
    (hHb : ∀n k ω,|H n k ω|≤C n)
    (F : ℝ → Ω → ℝ) (hFm : Measurable (fun w : ℝ × Ω=>F w.1 w.2))
    (CF : ℝ) (hFb : ∀s ω,|F s ω|≤CF)
    (he : Tendsto (fun n=>∫ω,(∫s in Ioc 0 d.T,(d.uniformStepField n (H n) s ω-F s ω)^2*θ s ω) ∂μ)
      atTop (𝓝 0)) :
    ∃J : Icc (0:ℝ) d.T → Ω → ℝ,Martingale J ℱ μ ∧
      d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ F J ∧
      (∀t,Tendsto (fun n=>∫ω,
        (elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n+1) t ω-J t ω)^2 ∂μ)
        atTop (𝓝 0)) := by
  let ν:=d.bracketEnergyMeasure μ θ
  letI : IsFiniteMeasure ν:=d.bracketEnergyMeasure_finite μ θ hθi
  let Fn:=fun n (w : Ω × ℝ)=>d.uniformStepField n (H n) w.2 w.1
  let V:=fun w : Ω × ℝ=>F w.2 w.1
  let X:=fun n=>elementaryMartingaleIntegral W (d.scalarNormalizationGrid hT.le n) (H n) (n+1)
  let S:=fun n=>elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n+1)
  have hFn (n : ℕ) : MemLp (Fn n) 2 ν :=
    (memLp_const (C n)).mono'
      ((d.uniformStepField_measurable n (H n) (fun k=>((hHa n k).mono (ℱ.le _)).measurable)).comp
        measurable_swap).aestronglyMeasurable (ae_of_all _ (fun w=>hHb n _ w.1))
  have hV:MemLp V 2 ν :=(memLp_const CF).mono'
    (hFm.comp measurable_swap).aestronglyMeasurable (ae_of_all _ (fun w=>hFb w.2 w.1))
  have hX (n : ℕ) : MemLp (X n) 2 μ :=elementaryMartingaleIntegral_memLp_two μ W hW2 _ _ (n+1)
    (fun k _=>((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) (C n) (fun k _=>hHb n k)
  have hid (n : ℕ) : (∫w,(Fn n w-V w)^2 ∂ν)=
      ∫ω,(∫s in Ioc 0 d.T,(d.uniformStepField n (H n) s ω-F s ω)^2*θ s ω) ∂μ :=
    d.bracketEnergyMeasure_square_integral μ θ hθm hθi hθn
      (fun s ω=>d.uniformStepField n (H n) s ω-F s ω)
      ((d.uniformStepField_measurable n (H n) (fun k=>((hHa n k).mono (ℱ.le _)).measurable)).sub hFm)
      (C n+CF) (fun s ω=>(abs_sub _ _).trans (add_le_add (hHb n _ ω) (hFb s ω)))
  have he':Tendsto (fun n=>∫w,(Fn n w-V w)^2 ∂ν) atTop (𝓝 0):=by simpa only [hid] using he
  have hcross (n m : ℕ) : (∫ω,(X n ω-X m ω)^2 ∂μ)=∫w,(Fn n w-Fn m w)^2 ∂ν := by
    change _=∫w,(d.uniformStepField n (H n) w.2 w.1-d.uniformStepField m (H m) w.2 w.1)^2 ∂ν
    rw [show (∫w,(d.uniformStepField n (H n) w.2 w.1-d.uniformStepField m (H m) w.2 w.1)^2 ∂ν)=
      ∫ω,(∫s in Ioc 0 d.T,(d.uniformStepField n (H n) s ω-d.uniformStepField m (H m) s ω)^2*θ s ω) ∂μ from
        d.bracketEnergyMeasure_square_integral μ θ hθm hθi hθn
          (fun s ω=>d.uniformStepField n (H n) s ω-d.uniformStepField m (H m) s ω)
          (((d.uniformStepField_measurable n (H n) (fun k=>((hHa n k).mono (ℱ.le _)).measurable))).sub
            (d.uniformStepField_measurable m (H m) (fun k=>((hHa m k).mono (ℱ.le _)).measurable)))
          (C n+C m) (fun s ω=>(abs_sub _ _).trans (add_le_add (hHb n _ ω) (hHb m _ ω)))]
    exact d.uniformStepTerminal_cross_variableBracket_isometry hT μ ℱ W θ hW hQ hW2
      hθi.prod_right_ae n m (H n) (H m)
      (hHa n) (hHa m) (C n) (C m) (hC n) (hC m) (hHb n) (hHb m)
  have hc:∀ε>0,∃N,∀n≥N,∀m≥N,(∫ω,(X n ω-X m ω)^2 ∂μ)<ε := by
    intro ε hε
    have hh:=Metric.tendsto_atTop.mp he' (ε/4) (by positivity)
    obtain ⟨N,hN⟩:=hh
    refine ⟨N,fun n hn m hm=>?_⟩
    rw [hcross]
    have hn':(∫w,(Fn n w-V w)^2 ∂ν)<ε/4:=by
      have h:=hN n hn
      simp only [Real.dist_eq,sub_zero] at h
      exact (le_abs_self _).trans_lt h
    have hm':(∫w,(Fn m w-V w)^2 ∂ν)<ε/4:=by
      have h:=hN m hm
      simp only [Real.dist_eq,sub_zero] at h
      exact (le_abs_self _).trans_lt h
    have hb:=integral_square_error_triangle ν (Fn n) V (Fn m) (hFn n) hV (hFn m)
    have heq:(∫w,(V w-Fn m w)^2 ∂ν)=∫w,(Fn m w-V w)^2 ∂ν:=
      integral_congr_ae (ae_of_all _ (fun _=>sub_sq_comm _ _))
    rw [heq] at hb
    linarith
  obtain ⟨Y,hY,-⟩:=exists_L2_limit_of_square_cauchy μ X hX hc
  let tT:Icc (0:ℝ) d.T:=⟨d.T,hT.le,le_rfl⟩
  have hterm (n : ℕ) : S n tT=X n:=by
    funext ω
    simp only [S,X,elementaryMartingaleProcess,elementaryMartingaleSegment,elementaryMartingaleIntegral]
    congr 1
    funext k
    rw [min_eq_right (show d.scalarNormalizationGrid hT.le n (k+1)≤tT from
      (d.scalarNormalizationGrid hT.le n (k+1)).2.2),
      min_eq_right (show d.scalarNormalizationGrid hT.le n k≤tT from
        (d.scalarNormalizationGrid hT.le n k).2.2)]
  have hS2 (n t) : MemLp (S n t) 2 μ:=elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
    (fun k _=>((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) (C n) (fun k _=>hHb n k) t
  have heClasses (n : ℕ) : (hS2 n tT).toLp (S n tT)=(hX n).toLp (X n) := by
    apply Lp.ext
    filter_upwards [(hS2 n tT).coeFn_toLp,(hX n).coeFn_toLp] with ω hs hx
    rw [hs,hx]
    exact congrFun (hterm n) ω
  have hSl:Tendsto (fun n=>(hS2 n tT).toLp (S n tT)) atTop (𝓝 Y):=by
    simpa only [heClasses] using hY
  obtain ⟨J,hJM,hJ2,hJl,-⟩:=martingale_limit_of_terminal_L2_limit μ ℱ S
    (fun n=>elementaryMartingaleProcess_martingale μ ℱ W hW hW2 _
      (d.scalarNormalizationGrid_monotone hT n) _ (hHa n) (C n) (hHb n) (n+1))
    hS2 tT (fun t=>t.2.2) Y hSl
  exact ⟨J,hJM,⟨hFm,⟨CF,hFb⟩,hJ2,H,C,hC,hHa,hHb,he,hJl⟩,hJl⟩

/-- The same actual completion without retaining the chosen step limits in
the result. -/
theorem exists_uniformGridBracketDensityItoIntegral_of_step_energy
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (θ : ℝ→Ω→ℝ) (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (H : ℕ → ℕ → Ω → ℝ) (C : ℕ → ℝ) (hC : ∀n,0≤C n)
    (hHa : ∀n k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H n k))
    (hHb : ∀n k ω,|H n k ω|≤C n)
    (F : ℝ → Ω → ℝ) (hFm : Measurable (fun w : ℝ × Ω=>F w.1 w.2))
    (CF : ℝ) (hFb : ∀s ω,|F s ω|≤CF)
    (he : Tendsto (fun n=>∫ω,(∫s in Ioc 0 d.T,(d.uniformStepField n (H n) s ω-F s ω)^2*θ s ω) ∂μ)
      atTop (𝓝 0)) :
    ∃J : Icc (0:ℝ) d.T → Ω → ℝ,Martingale J ℱ μ ∧
      d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ F J := by
  obtain ⟨J,hJM,hJI,-⟩:=d.exists_uniformGridBracketDensityItoIntegral_of_step_energy_and_limits
    hT μ ℱ W hW θ hθm hθi hθn hQ hW2 H C hC hHa hHb F hFm CF hFb he
  exact ⟨J,hJM,hJI⟩

end OriginalLSVCoefficientValues
end
end LSV
