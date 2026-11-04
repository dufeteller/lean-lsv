import LSV.ScalarUniformTightness
import LSV.ScalarLawCompactnessTools

open MeasureTheory Set Filter Topology
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- One compact subset of the space of probabilities contains all the
concrete scalar laws, jointly in approximation index and time. -/
theorem scalarCenteredLaw_compact_closure (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    IsCompact (closure (range (fun nt : ℕ × Icc (0:ℝ) d.T =>
      d.scalarCenteredLaw hT nt.1 lam hlam μ₀ nt.2 nt.2.property))) := by
  apply isCompact_closure_of_isTightMeasureSet
  convert d.scalarCenteredLaw_isTight hT lam hlam μ₀ using 1
  ext μ
  simp only [mem_ofPred_eq,mem_range,exists_exists_eq_and]

/-- All indices, including the finite exceptional initial segment, have
equicontinuous moments against every fixed smooth compact test. -/
theorem scalarCenteredLaw_smooth_moment_equicontinuous
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (f : ScalarSmoothCompactTest) :
    Equicontinuous (fun n (t : Icc (0:ℝ) d.T) =>
      ∫ x,f.1 x ∂(d.scalarCenteredLaw hT n lam hlam μ₀ t t.property : Measure ℝ)) := by
  obtain ⟨C,hC,hb⟩ := d.scalarCenteredLaw_compact_test_uniform_modulus hT f.1 f.2.1 f.2.2
  apply equicontinuous_of_eventual_lipschitz _ _ C hC
  · filter_upwards [hb] with n hn
    intro s t
    simpa only [Subtype.dist_eq,Real.dist_eq] using
      hn lam hlam μ₀ t s t.property s.property
  · intro n
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.1).comp
      (d.scalarClassicalDensity hT n lam hlam μ₀).centeredLaw_continuous

/-- A single subsequence converges at ALL times to one narrowly continuous
probability curve. Every bounded continuous test converges uniformly in
time along that same subsequence. This theorem constructs compactness only;
the limit equation and uniqueness are separate obligations. -/
theorem scalarCenteredLaw_exists_common_curve
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    ∃ q : C(Icc (0:ℝ) d.T, ProbabilityMeasure ℝ), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      (∀ f : ℝ →ᵇ ℝ, TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T) =>
          ∫ x,f x ∂(d.scalarCenteredLaw hT (σ n) lam hlam μ₀ t t.property : Measure ℝ))
        (fun t => ∫ x,f x ∂(q t : Measure ℝ)) atTop) ∧
      q ⟨0,le_rfl,hT.le⟩=μ₀.map Prod.fst := by
  letI : MetricSpace (ProbabilityMeasure ℝ) := TopologicalSpace.metrizableSpaceMetric _
  let K := closure (range (fun nt : ℕ × Icc (0:ℝ) d.T =>
    d.scalarCenteredLaw hT nt.1 lam hlam μ₀ nt.2 nt.2.property))
  have hk : IsCompact K := d.scalarCenteredLaw_compact_closure hT lam hlam μ₀
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let Q : ℕ → Icc (0:ℝ) d.T → K := fun n t =>
    ⟨d.scalarCenteredLaw hT n lam hlam μ₀ t t.property,subset_closure ⟨(n,t),rfl⟩⟩
  let φ : K → ScalarSmoothCompactTest → ℝ := fun μ f => ∫ x,f.1 x ∂(μ.1 : Measure ℝ)
  have hcφ : Continuous φ := continuous_pi (fun f =>
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.1).comp continuous_subtype_val)
  have hiφ : Function.Injective φ := by
    intro μ ν he
    apply Subtype.ext
    exact scalar_probability_eq_of_smooth_compact_moments μ.1 ν.1 (fun f => congrFun he f)
  have he : Equicontinuous Q := compact_equicontinuous_of_separating_tests φ hcφ hiφ Q
    (fun f => d.scalarCenteredLaw_smooth_moment_equicontinuous hT lam hlam μ₀ f)
  let F : ℕ → (Icc (0:ℝ) d.T →ᵇ K) := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨Q n,he.continuous n⟩
  have heF : Equicontinuous ((↑) : range F → Icc (0:ℝ) d.T → K) := by
    have hh := he.comp (fun f : range F => f.property.choose)
    convert hh using 1
    funext f t
    exact congrArg (fun g : Icc (0:ℝ) d.T →ᵇ K => g t) f.property.choose_spec.symm
  have hcompact : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli univ isCompact_univ (range F)
      (fun _ _ _ => mem_univ _) heF
  obtain ⟨qK,_,σ,hσ,hlim⟩ := hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  let q : C(Icc (0:ℝ) d.T, ProbabilityMeasure ℝ) :=
    ⟨fun t => (qK t).1,continuous_subtype_val.comp qK.continuous⟩
  have htests : ∀ f : ℝ →ᵇ ℝ, TendstoUniformly
      (fun n (t : Icc (0:ℝ) d.T) =>
        ∫ x,f x ∂(d.scalarCenteredLaw hT (σ n) lam hlam μ₀ t t.property : Measure ℝ))
      (fun t => ∫ x,f x ∂(q t : Measure ℝ)) atTop := by
    intro f
    have hf : Continuous (fun μ : K => ∫ x,f x ∂(μ.1 : Measure ℝ)) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_subtype_val
    exact (CompactSpace.uniformContinuous_of_continuous hf).comp_tendstoUniformly hu
  refine ⟨q,σ,hσ,htests,?_⟩
  have hzero : Tendsto
      (fun n => d.scalarCenteredLaw hT (σ n) lam hlam μ₀ 0 ⟨le_rfl,hT.le⟩)
      atTop (𝓝 (q ⟨0,le_rfl,hT.le⟩)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (fun f =>
      (htests f).tendsto_at ⟨0,le_rfl,hT.le⟩)
  exact tendsto_nhds_unique hzero
    ((d.scalarCenteredLaw_initial_tendsto hT lam hlam μ₀).comp hσ.tendsto_atTop)

end OriginalLSVCoefficientValues
end
end LSV
