import LSV.Classical.WholeSpaceGaussianOccupation
import LSV.Classical.WholeSpaceGaussianKilledExhaustion
import LSV.PlanarKilledOccupationL1
import LSV.WeightedProducts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The coefficient averages are contractions between the original and
regularized occupation spaces. In particular, one can approximate a Borel
coefficient before smoothing, with the same error for every ε. -/
theorem timeGaussianCoefficient_occupation_contraction
    (ε : ℝ) (hε : 0<ε) (f g : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (hgi : Integrable g ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous)) :
    let qε := (compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
      (C.timeGaussianLaw ε) (C.timeGaussianLaw_continuous ε)
    let D := fun w => C.timeGaussianCoefficient ε f w-C.timeGaussianCoefficient ε g w
    Integrable D qε ∧
      (∫w, |D w| ∂qε) ≤
        ∫w, |f w-g w| ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  let ν := compactTimeMeasure d.T
  let q := ν⊗ₘ narrowContinuousKernel C.law C.continuous
  let qε := ν⊗ₘ narrowContinuousKernel (C.timeGaussianLaw ε) (C.timeGaussianLaw_continuous ε)
  let D := fun w => C.timeGaussianCoefficient ε f w-C.timeGaussianCoefficient ε g w
  let V := fun t : ℝ => ε*(1+t)
  let G := fun w : ℝ × (ℝ × ℝ) => spatialGaussianLawWeight (C.law w.1) (V w.1)
    (fun y => f (w.1,y)-g (w.1,y)) w.2
  have hV : ∀ᵐt ∂ν, 0<V t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T))]
      with t ht
    exact mul_pos hε (by linarith [ht.1])
  obtain ⟨hG,hGb⟩ := spatialGaussianLawWeight_integrable_occupation_norm_le ν C.law C.continuous
    V (by dsimp [V]; fun_prop) hV (fun w => f w-g w) (hf.sub hg) (hfi.sub hgi)
  have hs (u : ℝ × (ℝ × ℝ) → ℝ) (hi : Integrable u q) :
      ∀ᵐt ∂ν, Integrable (fun y => u (t,y)) (C.law t : Measure (ℝ × ℝ)) :=
    ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).1
  have hEq : (fun w => D w*C.timeGaussianDensity ε w)=ᵐ[ν.prod volume] G := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hs f hfi),
      Measure.quasiMeasurePreserving_fst.ae (hs g hgi),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume)
        (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T)))] with w hwf hwg hwt
    have hp : 0<V w.1 := mul_pos hε (by linarith [hwt.1])
    dsimp only [D]
    rw [sub_mul,mul_comm _ (C.timeGaussianDensity ε w),C.timeGaussianCoefficient_flux ε hε f w hwt.1,
      mul_comm _ (C.timeGaussianDensity ε w),C.timeGaussianCoefficient_flux ε hε g w hwt.1]
    unfold G spatialGaussianLawWeight
    simp only [mul_sub]
    exact (integral_sub
      (spatialGaussianLawWeight_slice_integrable _ _ hp _ hwf _)
      (spatialGaussianLawWeight_slice_integrable _ _ hp _ hwg _)).symm
  have hDi : Integrable D qε :=
    C.timeGaussianCoefficient_integrable_occupation ε hε D (hG.congr hEq.symm)
  refine ⟨hDi,?_⟩
  change (∫w, |D w| ∂qε) ≤ _
  rw [show qε = _ from C.timeGaussianLaw_occupation ε hε,
    integral_withDensity_ofReal _ (C.timeGaussianDensity ε)
      (C.timeGaussianDensity_measurable ε).aemeasurable]
  · have he : (fun w => C.timeGaussianDensity ε w * |D w|)=ᵐ[ν.prod volume] fun w => ‖G w‖ := by
      filter_upwards [hEq,Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T)))] with w hw ht
      rw [←hw,Real.norm_eq_abs,abs_mul,abs_of_nonneg (C.timeGaussianDensity_positive ε hε w ht.1).le,
        mul_comm]
    rw [integral_congr_ae he]
    simpa only [Real.norm_eq_abs,G,q,ν] using hGb
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T)))] with w hw
    exact (C.timeGaussianDensity_positive ε hε w hw.1).le

/-- Smoothing a bounded weight preserves its bound because the same
positive density normalizes its weighted Gaussian integral. -/
theorem timeGaussianCoefficient_bounded
    (ε : ℝ) (hε : 0<ε) (g : ℝ × (ℝ × ℝ) → ℝ) (hg : Measurable g)
    (K : ℝ) (hK : 0≤K) (hb : ∀w, |g w|≤K)
    (w : ℝ × (ℝ × ℝ)) (ht : 0≤w.1) :
    |C.timeGaussianCoefficient ε g w|≤K := by
  let V := ε*(1+w.1)
  have hV : 0<V := mul_pos hε (by linarith)
  have hp := C.timeGaussianDensity_positive ε hε w ht
  have hgi : Integrable (fun y => |g (w.1,y)|) (C.law w.1 : Measure (ℝ × ℝ)) :=
    (integrable_const K).mono' (continuous_abs.measurable.comp (hg.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (ae_of_all _ (fun y=> by rw [Real.norm_eq_abs,abs_abs]; exact hb _))
  have hN := spatialGaussianLawWeight_norm_le (C.law w.1) V hV (fun y=>g (w.1,y)) w.2
  have hbound : spatialGaussianLawWeight (C.law w.1) V (fun y=>|g (w.1,y)|) w.2 ≤
      C.timeGaussianDensity ε w*K := by
    unfold spatialGaussianLawWeight
    rw [show C.timeGaussianDensity ε w*K =
      ∫y,spatialGaussianKernel V (w.2-y)*K ∂(C.law w.1 : Measure (ℝ × ℝ)) from by
        rw [integral_mul_const]
        simp [timeGaussianDensity,gaussianDensity,spatialGaussianLawDensity,spatialGaussianLawWeight,V]]
    exact integral_mono (spatialGaussianLawWeight_slice_integrable _ _ hV _ hgi _)
      (spatialGaussianLawWeight_slice_integrable _ _ hV _ (integrable_const K) _)
      (fun y=>mul_le_mul_of_nonneg_left (hb _) (spatialGaussianKernel_positive V hV _).le)
  apply le_of_mul_le_mul_left _ hp
  rw [←abs_of_pos hp,←abs_mul,C.timeGaussianCoefficient_flux ε hε g w ht]
  exact (by simpa only [Real.norm_eq_abs, abs_of_pos hp] using hN.trans hbound)

/-- Clipping after Gaussian averaging has no larger occupation error
than clipping before Gaussian averaging. -/
theorem timeGaussianCoefficient_clip_error
    (ε : ℝ) (hε : 0<ε) (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (hfi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (K : ℝ) (hK : 0≤K) :
    let qε := (compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
      (C.timeGaussianLaw ε) (C.timeGaussianLaw_continuous ε)
    let E := fun w => |C.timeGaussianCoefficient ε f w-clip K (C.timeGaussianCoefficient ε f w)|
    Integrable E qε ∧ (∫w, E w ∂qε) ≤
      ∫w, |f w-clip K (f w)| ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  let q := (compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous
  let qε := (compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
    (C.timeGaussianLaw ε) (C.timeGaussianLaw_continuous ε)
  let g := fun w => clip K (f w)
  let E := fun w => |C.timeGaussianCoefficient ε f w-clip K (C.timeGaussianCoefficient ε f w)|
  let D := fun w => C.timeGaussianCoefficient ε f w-C.timeGaussianCoefficient ε g w
  have hg : Measurable g := (continuous_clip K).measurable.comp hf
  have hgi : Integrable g q := by
    apply hfi.abs.mono' hg.aestronglyMeasurable
    exact ae_of_all _ (fun w => by
      simp only [Real.norm_eq_abs,g]
      calc
        |clip K (f w)| ≤ |f w| := by
          by_cases ha : |f w|≤K
          · rw [clip_eq _ _ ha]
          · exact (clip_abs_le K _ hK).trans (le_of_lt (lt_of_not_ge ha))
        _ = |f w| := rfl)
  obtain ⟨hD,hDb⟩ := C.timeGaussianCoefficient_occupation_contraction ε hε f g hf hg hfi hgi
  have hKmin (a b : ℝ) (hb : |b|≤K) : |a-clip K a|≤|a-b| := by
    have hbl := abs_le.mp hb
    by_cases ha : |a|≤K
    · rw [clip_eq _ _ ha,sub_self,abs_zero]
      exact abs_nonneg _
    · by_cases hl : a < -K
      · have hcl : clip K a = -K := by
          unfold clip
          rw [min_eq_left (by linarith),max_eq_left hl.le]
        rw [hcl,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
        linarith
      · have hu : K<a := by
          by_contra! hua
          exact ha (abs_le.mpr ⟨le_of_not_gt hl,hua⟩)
        have hcl : clip K a = K := by
          unfold clip
          rw [min_eq_right hu.le,max_eq_right (by linarith)]
        rw [hcl,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
        linarith
  have hle : ∀ᵐw ∂qε, E w≤|D w| := by
    have htime : ∀ᵐw ∂qε, w.1∈Icc 0 d.T := by
      rw [show qε = _ from C.timeGaussianLaw_occupation ε hε]
      exact (withDensity_absolutelyContinuous _ _).ae_le
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
    filter_upwards [htime] with w hw
    exact hKmin _ _ (C.timeGaussianCoefficient_bounded ε hε g hg K hK
      (fun u => clip_abs_le K (f u) hK) w hw.1)
  have hme := continuous_abs.measurable.comp ((C.timeGaussianCoefficient_measurable ε f hf).sub
    ((continuous_clip K).measurable.comp (C.timeGaussianCoefficient_measurable ε f hf)))
  have hEi : Integrable E qε := hD.abs.mono' hme.aestronglyMeasurable
    (hle.mono (fun w hw => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hw))
  exact ⟨hEi,(integral_mono_ae hEi hD.abs hle).trans hDb⟩

/-- The bound transfers to the actual occupation of surviving paths. -/
theorem timeGaussianKilledOccupation_clip_error
    (ε : ℝ) (hε : 0<ε) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ)
    (hd : ∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T P R s≤
      (C.timeGaussianLaw ε s.1:Measure (ℝ×ℝ))) (t : Icc (0:ℝ) d.T)
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (hfi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (K : ℝ) (hK : 0≤K) :
    let E := fun w => |C.timeGaussianCoefficient ε f w-clip K (C.timeGaussianCoefficient ε f w)|
    Integrable E (planarKilledOccupation d.T hT.le P R t) ∧
    (∫w, E w ∂planarKilledOccupation d.T hT.le P R t) ≤
      ∫w, |f w-clip K (f w)| ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  have hd' := C.timeGaussianKilledOccupation_le ε P R hd t
  obtain ⟨hi,hb⟩ := C.timeGaussianCoefficient_clip_error ε hε f hf hfi K hK
  exact ⟨hi.mono_measure hd', (integral_mono_measure hd' (ae_of_all _ (fun _ => abs_nonneg _)) hi).trans hb⟩

/-- The single original coefficient law supplies a vanishing clipping
budget, independently of ε and of the localization. -/
theorem occupation_clip_error_tendsto
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (hfi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous)) :
    Tendsto (fun N : ℕ => ∫w, |f w-clip (N:ℝ) (f w)|
      ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous)) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := fun (N : ℕ) w => |f w-clip (N:ℝ) (f w)|) (f := fun _ => (0:ℝ)) (fun w => |f w|)
    (fun N : ℕ => (continuous_abs.measurable.comp (hf.sub ((continuous_clip (N:ℝ)).measurable.comp hf))).aestronglyMeasurable)
    hfi.abs (fun N => ae_of_all _ (fun w => by
      rw [Real.norm_eq_abs,abs_abs]
      exact clip_error_le_abs _ _ (Nat.cast_nonneg _))) ?_
  · simpa using h
  · apply ae_of_all
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop |f w|] with N hN
    rw [clip_eq _ _ hN,sub_self,abs_zero]

/-- Markov's inequality for the total discarded part of each stopped
characteristic, on the same probability that drives the localized SDE. -/
theorem timeGaussianKilledOccupation_clip_path_probability
    (ε : ℝ) (hε : 0<ε) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ)
    (hd : ∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T P R s≤
      (C.timeGaussianLaw ε s.1:Measure (ℝ×ℝ)))
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (hfi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (K : ℝ) (hK : 0≤K) (r : ℝ) :
    let E := fun w => |C.timeGaussianCoefficient ε f w-clip K (C.timeGaussianCoefficient ε f w)|
    r*(P:Measure _).real {u | r≤planarPathCoefficientIntegral E d.T hT.le
      (planarPathExit d.T hT.le R u) u} ≤
      ∫w, |f w-clip K (f w)| ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  let tT : Icc (0:ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
  let E := fun w => |C.timeGaussianCoefficient ε f w-clip K (C.timeGaussianCoefficient ε f w)|
  have hm := C.timeGaussianCoefficient_measurable ε f hf
  have hE : Measurable E := continuous_abs.measurable.comp
    (hm.sub ((continuous_clip K).measurable.comp hm))
  obtain ⟨hi,hb⟩ := C.timeGaussianKilledOccupation_clip_error ε hε P R hd tT f hf hfi K hK
  obtain ⟨hpath,he⟩ := planarKilledOccupation_integrable_primitive
    d.T hT.le P R tT E hE hi
  have hmin (u : C(Icc (0:ℝ) d.T,ℝ×ℝ)) : min tT (planarPathExit d.T hT.le R u) =
      planarPathExit d.T hT.le R u :=
    min_eq_right (planarPathExit d.T hT.le R u).2.2
  have heq : (fun u : C(Icc (0:ℝ) d.T,ℝ×ℝ) =>
      planarPathCoefficientIntegral E d.T hT.le (min tT (planarPathExit d.T hT.le R u)) u) =
      (fun u => planarPathCoefficientIntegral E d.T hT.le (planarPathExit d.T hT.le R u) u) :=
    funext (fun u => congrArg (fun s : Icc (0:ℝ) d.T => planarPathCoefficientIntegral E d.T hT.le s u)
      (hmin u))
  rw [heq] at hpath he
  have hnonneg : ∀ᵐu ∂(P:Measure _), 0≤planarPathCoefficientIntegral E d.T hT.le
      (planarPathExit d.T hT.le R u) u := ae_of_all _ (fun _ => integral_nonneg (fun _ => abs_nonneg _))
  exact (mul_meas_ge_le_integral_of_nonneg hnonneg hpath r).trans (he.symm.trans_le hb)

/-- A threshold chosen from the original occupation works simultaneously
for every killed path law dominated by a smoothed marginal curve. -/
theorem timeGaussianKilledOccupation_uniform_clip_probability
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (hfi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (r δ : ℝ) (hr : 0<r) (hδ : 0<δ) :
    ∃K : ℕ, ∀ε : ℝ, 0<ε →
      ∀(P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ),
      (∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T P R s≤
        (C.timeGaussianLaw ε s.1:Measure (ℝ×ℝ))) →
      let E := fun w => |C.timeGaussianCoefficient ε f w-
        clip (K:ℝ) (C.timeGaussianCoefficient ε f w)|
      (P:Measure _).real {u | r≤planarPathCoefficientIntegral E d.T hT.le
        (planarPathExit d.T hT.le R u) u}<δ := by
  obtain ⟨K,hK⟩ := ((C.occupation_clip_error_tendsto f hf hfi).eventually
    (gt_mem_nhds (mul_pos hr hδ))).exists
  refine ⟨K,?_⟩
  intro ε hε P R hd
  have hb := C.timeGaussianKilledOccupation_clip_path_probability ε hε P R hd f hf hfi
    (K:ℝ) (Nat.cast_nonneg _) r
  exact lt_of_mul_lt_mul_left (hb.trans_lt hK) hr.le

/-- A fixed clipping threshold gives a time modulus outside an event of
arbitrarily small probability, uniformly in the smoothing and the radius.
This applies to each of the four physical coefficients of the diagonal
family. The additive heat covariance has a deterministic time modulus. -/
theorem timeGaussianKilledCoefficient_uniform_time_modulus
    (H : WholeSpaceGeneratorFluxes C) (i : Fin 4) (r δ : ℝ) (hr : 0<r) (hδ : 0<δ) :
    ∃K : ℕ, ∀ε : ℝ, 0<ε →
      ∀(P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ),
      (∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T P R s≤
        (C.timeGaussianLaw ε s.1:Measure (ℝ×ℝ))) →
      let F := C.timeGaussianCoefficient ε (C.generatorCoefficientVector i)
      let E := fun w => |F w-clip (K:ℝ) (F w)|
      let τ := planarPathExit d.T hT.le R
      (P:Measure _).real {u | r≤planarPathCoefficientIntegral E d.T hT.le (τ u) u}<δ ∧
      ∀ᵐu ∂(P:Measure _), planarPathCoefficientIntegral E d.T hT.le (τ u) u<r →
        ∀s t : Icc (0:ℝ) d.T,s≤t →
          |planarPathCoefficientIntegral F d.T hT.le (min t (τ u)) u-
            planarPathCoefficientIntegral F d.T hT.le (min s (τ u)) u|≤(K:ℝ)*(t.1-s.1)+r := by
  let f := C.generatorCoefficientVector i
  have hf : Measurable f := C.generatorCoefficientVector_measurable H i
  have hi := C.generatorCoefficientVector_integrable_occupation H i
  obtain ⟨K,hK⟩ := C.timeGaussianKilledOccupation_uniform_clip_probability f hf hi r δ hr hδ
  refine ⟨K,?_⟩
  intro ε hε P R hd
  refine ⟨hK ε hε P R hd,?_⟩
  let F := C.timeGaussianCoefficient ε f
  let E := fun w => |F w-clip (K:ℝ) (F w)|
  have hF : Measurable F := C.timeGaussianCoefficient_measurable ε f hf
  have hE : Measurable E := continuous_abs.measurable.comp
    (hF.sub ((continuous_clip (K:ℝ)).measurable.comp hF))
  have hE0 (w : ℝ×(ℝ×ℝ)) : 0≤E w := abs_nonneg _
  have hFE (w : ℝ×(ℝ×ℝ)) : |F w|≤(K:ℝ)+E w := by
    have hh := abs_add_le (clip (K:ℝ) (F w)) (F w-clip (K:ℝ) (F w))
    rw [add_sub_cancel] at hh
    exact hh.trans (add_le_add (clip_abs_le _ _ (Nat.cast_nonneg _)) le_rfl)
  have hEi := (C.timeGaussianKilledOccupation_clip_error ε hε P R hd
    ⟨d.T,hT.le,le_rfl⟩ f hf hi (K:ℝ) (Nat.cast_nonneg _)).1
  filter_upwards [planarKilledPrimitive_increment_le d.T hT.le P R F E hF hE
    (K:ℝ) (Nat.cast_nonneg _) hE0 hFE hEi] with u hu
  intro hsmall s t hst
  exact (hu s t hst).trans (by gcongr)

/-- Localization leaves the stopped drift and covariance primitives
unchanged. The capped exit endpoint is handled by the occupation identity. -/
theorem localizedGaussianField_stopped_characteristics
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (n : ℕ)
    (t : Icc (0:ℝ) d.T) (u : C(Icc (0:ℝ) d.T,ℝ×ℝ)) :
    let R := 2*((n:ℝ)+1)
    let τ := min t (planarPathExit d.T hT.le R u)
    let F := C.localizedGaussianField H ε (4*n+3)
    (∀i : Fin 2, planarPathCoefficientIntegral (F.drift i) d.T hT.le τ u =
      planarPathCoefficientIntegral (C.timeGaussianDrift ε i) d.T hT.le τ u) ∧
    (∀i : Fin 3, planarPathCoefficientIntegral (F.covariance i) d.T hT.le τ u =
      planarPathCoefficientIntegral (C.timeGaussianCovariance ε i) d.T hT.le τ u) := by
  let R := 2*((n:ℝ)+1)
  have he (A B : ℝ×(ℝ×ℝ)→ℝ)
      (hAB : ∀s∈Icc 0 d.T,∀z∈Metric.closedBall (0:ℝ×ℝ) (((4*n+3:ℕ):ℝ)+1),
        A (s,z)=B (s,z)) :
      planarPathCoefficientIntegral A d.T hT.le (min t (planarPathExit d.T hT.le R u)) u =
      planarPathCoefficientIntegral B d.T hT.le (min t (planarPathExit d.T hT.le R u)) u := by
    rw [←planarKilledOccupation_path_primitive d.T hT.le R t A u,
      ←planarKilledOccupation_path_primitive d.T hT.le R t B u]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    let q := scalarTimeClamp d.T hT.le s
    change {g | PlanarPathAlive R q g}.indicator (fun g=>A (s,g q)) u =
      {g | PlanarPathAlive R q g}.indicator (fun g=>B (s,g q)) u
    by_cases ha : PlanarPathAlive R q u
    · have ht : s∈Icc (0:ℝ) d.T := ⟨hs.1.le,hs.2.trans t.2.2⟩
      have hz := (planarPathAlive_iff hT.le R q u).mp ha q le_rfl
      have hball : u q∈Metric.closedBall (0:ℝ×ℝ) (((4*n+3:ℕ):ℝ)+1) := by
        rw [Metric.mem_closedBall,dist_zero_right]
        push_cast
        have hn := Nat.cast_nonneg (α:=ℝ) n
        dsimp [R] at hz
        linarith
      simpa only [Set.indicator_of_mem (show u∈{g | PlanarPathAlive R q g} from ha)] using
        hAB s ht (u q) hball
    · simp only [Set.indicator_of_notMem (show u∉{g | PlanarPathAlive R q g} from ha)]
  exact ⟨fun i => he _ _ (fun s hs z hz =>
    (C.localizedGaussianField_eq_on_closedBall ε (4*n+3) s hs z hz).2 i),
    fun i => he _ _ (fun s hs z hz =>
    (C.localizedGaussianField_eq_on_closedBall ε (4*n+3) s hs z hz).1 i)⟩

/-- The same modulus holds for the five generator coefficients, including
the additive heat correction for the two diagonal entries. -/
theorem timeGaussianKilledGenerator_uniform_time_modulus
    (H : WholeSpaceGeneratorFluxes C) (i : Fin 5) (r δ : ℝ) (hr : 0<r) (hδ : 0<δ) :
    ∃K : ℕ, ∀ε : ℝ, 0<ε → ε≤1 →
      ∀(P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ),
      (∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T P R s≤
        (C.timeGaussianLaw ε s.1:Measure (ℝ×ℝ))) →
      ∃bad : Set C(Icc (0:ℝ) d.T,ℝ×ℝ), MeasurableSet bad ∧ (P:Measure _).real bad<δ ∧
        ∀ᵐu ∂(P:Measure _), u∉bad → ∀s t : Icc (0:ℝ) d.T,s≤t →
          let G := C.timeGaussianGeneratorVector ε i
          let τ := planarPathExit d.T hT.le R u
          |planarPathCoefficientIntegral G d.T hT.le (min t τ) u-
            planarPathCoefficientIntegral G d.T hT.le (min s τ) u|≤((K:ℝ)+1)*(t.1-s.1)+r := by
  let j : Fin 4 := (![0,3,0,1,2] : Fin 5→Fin 4) i
  let f := C.generatorCoefficientVector j
  have hf : Measurable f := C.generatorCoefficientVector_measurable H j
  have hi := C.generatorCoefficientVector_integrable_occupation H j
  obtain ⟨K,hK⟩ := C.timeGaussianKilledOccupation_uniform_clip_probability f hf hi r δ hr hδ
  refine ⟨K,?_⟩
  intro ε hε hε1 P R hd
  let F := C.timeGaussianCoefficient ε f
  let G := C.timeGaussianGeneratorVector ε i
  let E := fun w => |F w-clip (K:ℝ) (F w)|
  let bad := {u : C(Icc (0:ℝ) d.T,ℝ×ℝ) |
    r≤planarPathCoefficientIntegral E d.T hT.le (planarPathExit d.T hT.le R u) u}
  have hF : Measurable F := C.timeGaussianCoefficient_measurable ε f hf
  have hm (k : Fin 4) := C.timeGaussianCoefficient_measurable ε (C.generatorCoefficientVector k)
    (C.generatorCoefficientVector_measurable H k)
  have hG : Measurable G := by
    fin_cases i
    · exact (hm 0).neg.div_const 2
    · exact hm 3
    · exact ((hm 0).add_const ε).div_const 2
    · exact hm 1
    · exact ((hm 2).add_const ε).div_const 2
  have hE : Measurable E := continuous_abs.measurable.comp
    (hF.sub ((continuous_clip (K:ℝ)).measurable.comp hF))
  have hbadm : MeasurableSet bad :=
    planarKilledPrimitive_terminal_measurable d.T hT.le R E hE measurableSet_Ici
  refine ⟨bad,hbadm,hK ε hε P R hd,?_⟩
  have hE0 (w : ℝ×(ℝ×ℝ)) : 0≤E w := abs_nonneg _
  have hGF (w : ℝ×(ℝ×ℝ)) : |G w|≤|F w|+1 := by
    have hb : |F w+ε|/2 ≤ |F w|+1 := by
      have ht := abs_add_le (F w) ε
      rw [abs_of_pos hε] at ht
      linarith [abs_nonneg (F w)]
    fin_cases i
    · change |-(F w)/2|≤_
      rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_nonneg (F w)]
    · change |F w|≤_; linarith
    · change |(F w+ε)/2|≤_
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact hb
    · change |F w|≤_; linarith
    · change |(F w+ε)/2|≤_
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact hb
  have hGE (w : ℝ×(ℝ×ℝ)) : |G w|≤((K:ℝ)+1)+E w := by
    have hh := abs_add_le (clip (K:ℝ) (F w)) (F w-clip (K:ℝ) (F w))
    rw [add_sub_cancel] at hh
    have hk := clip_abs_le (K:ℝ) (F w) (Nat.cast_nonneg _)
    have h := hGF w
    change _ ≤ _+|F w-clip (K:ℝ) (F w)|
    linarith
  have hEi := (C.timeGaussianKilledOccupation_clip_error ε hε P R hd
    ⟨d.T,hT.le,le_rfl⟩ f hf hi (K:ℝ) (Nat.cast_nonneg _)).1
  filter_upwards [planarKilledPrimitive_increment_le d.T hT.le P R G E hG hE
    ((K:ℝ)+1) (by positivity) hE0 hGE hEi] with u hu
  intro hbad s t hst
  have hsmall : planarPathCoefficientIntegral E d.T hT.le (planarPathExit d.T hT.le R u) u<r :=
    lt_of_not_ge hbad
  exact (hu s t hst).trans (by gcongr)

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
