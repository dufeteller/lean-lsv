import LSV.ScalarWholeLineUniqueness
import LSV.ScalarSubsequenceCompactness

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Every subsequence has a further limit in the SAME uniqueness class.
The density, original PDE and initial trace are constructed together. -/
theorem scalarCenteredLaw_subsequence_score_density_curve
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
    (ζ : ℕ → ℕ) (hζ : StrictMono ζ) :
    ∃ q : ℝ → ProbabilityMeasure ℝ,HasScalarScoreDensityCurve q d.a d.T ∧
      q 0=μ₀.map Prod.fst ∧ ∃ σ : ℕ → ℕ,StrictMono σ ∧
      ∀ f : ℝ →ᵇ ℝ,TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T)=>∫ x,f x ∂(d.scalarCenteredLaw hT (ζ (σ n)) lam hlam μ₀ t t.property : Measure ℝ))
        (fun t=>∫ x,f x ∂(q t : Measure ℝ)) atTop := by
  obtain ⟨Q,σ,hσ,htests,hzero⟩ := d.scalarCenteredLaw_exists_common_subcurve hT lam hlam μ₀ ζ hζ
  let q := fun t=>Q (projIcc 0 d.T hT.le t)
  have hq : Continuous q := Q.continuous.comp continuous_projIcc
  have he (t : ℝ) (ht : t∈Icc 0 d.T) : q t=Q ⟨t,ht⟩ := by simp only [q,projIcc_of_mem _ ht]
  have hqzero : q 0=μ₀.map Prod.fst := by rw [he 0 ⟨le_rfl,hT.le⟩]; exact hzero
  have hlim : ∀ t∈Icc 0 d.T,Tendsto
      (fun n=>d.scalarCenteredTimeLaw hT (ζ (σ n)) lam hlam μ₀ t) atTop (𝓝 (q t)) := by
    intro t ht
    simp_rw [d.scalarCenteredTimeLaw_of_mem hT _ lam hlam μ₀ t ht,he t ht]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      (fun f=>(htests f).tendsto_at ⟨t,ht⟩)
  obtain ⟨C,hC,hbound⟩ := d.scalarCenteredLaw_limit_uniform_volume_bound hT K hK D DD hD hDD hb hsec
  have hdom := hbound lam hlam μ₀ q (ζ ∘ σ) (fun t ht=>hlim t ⟨ht.1.le,ht.2⟩)
  obtain ⟨p,hp,hpos,hdensity⟩ := narrowContinuousCurve_measurable_density q hq
  have hslice (t : ℝ) (ht : t∈Ioc 0 d.T) :
      volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ) ∧
      Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1 ∧
      (∀ᵐ x ∂volume,p (t,x)≤1+C*(1+(1/t)^((1:ℝ)/2))) := by
    have hac : (q t : Measure ℝ) ≪ volume :=
      (Measure.absolutelyContinuous_of_le (hdom t ht)).trans Measure.smul_absolutelyContinuous
    have hd := hdensity t hac
    have hpm : Measurable (fun x=>p (t,x)) := hp.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hi,hm⟩ := probability_density_integrable_mass (q t) _ hpm (fun x=>hpos (t,x)) hd
    refine ⟨hd,hi,hm,?_⟩
    have hnonneg : 0≤1+C*(1+(1/t)^((1:ℝ)/2)) :=
      add_nonneg zero_le_one (mul_nonneg hC.le
        (add_nonneg zero_le_one (Real.rpow_nonneg (div_nonneg zero_le_one ht.1.le) _)))
    exact probability_density_ae_le (q t) _ hpm hd _ hnonneg (hdom t ht)
  refine ⟨q,⟨hq,p,hp,hpos,C,hC,hslice,?_⟩,hqzero,σ,hσ,?_⟩
  · intro f hf hk
    refine scalar_continuous_weak_equation_integrated q hq d.a d.a_measurable d.T d.amax hT
      (d.amin_pos.le.trans d.amin_le_amax) (by
        intro t ht x
        rw [abs_of_pos (d.amin_pos.trans_le (d.a_bounds t ht x).1)]
        exact (d.a_bounds t ht x).2) f hf hk ?_
    intro β β' Kβ hβ hβ' hd hβT
    exact d.scalarCenteredLaw_limit_weak_equation hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
      q hq (ζ ∘ σ) (hζ.comp hσ) hlim f hf hk β β' Kβ hβ hβ' hd hβT
  · intro f
    have hfun : (fun t : Icc (0:ℝ) d.T=>∫ x,f x ∂(q t : Measure ℝ))=
        (fun t=>∫ x,f x ∂(Q t : Measure ℝ)) := by
      funext t
      rw [he t t.property]
    rw [hfun]
    exact htests f

/-- No extraction remains: the complete family of scalar circle laws,
recentered on R, converges uniformly in time against each bounded continuous
test to the unique score-controlled solution of the original scalar PDE. -/
theorem scalarCenteredLaw_exists_whole_sequence_limit
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ q : ℝ → ProbabilityMeasure ℝ,HasScalarScoreDensityCurve q d.a d.T ∧
      q 0=μ₀.map Prod.fst ∧
      (∀ ν : ℝ → ProbabilityMeasure ℝ,HasScalarScoreDensityCurve ν d.a d.T →
        ν 0=μ₀.map Prod.fst → ∀ t∈Icc 0 d.T,ν t=q t) ∧
      ∀ f : ℝ →ᵇ ℝ,TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T)=>∫ x,f x ∂(d.scalarCenteredLaw hT n lam hlam μ₀ t t.property : Measure ℝ))
        (fun t=>∫ x,f x ∂(q t : Measure ℝ)) atTop := by
  obtain ⟨q,hqD,hqzero,hunique,_,_,_⟩ :=
    d.scalarCenteredLaw_exists_unique_density_curve hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
  refine ⟨q,hqD,hqzero,hunique,?_⟩
  intro f
  let F : ℕ → (Icc (0:ℝ) d.T →ᵇ ℝ) := fun n=>BoundedContinuousFunction.mkOfCompact
    ⟨fun t=>∫ x,f x ∂(d.scalarCenteredTimeLaw hT n lam hlam μ₀ t : Measure ℝ),
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
        ((d.scalarCenteredTimeLaw_continuous hT n lam hlam μ₀).comp continuous_subtype_val)⟩
  let G : Icc (0:ℝ) d.T →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun t=>∫ x,f x ∂(q t : Measure ℝ),
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
        (hqD.1.comp continuous_subtype_val)⟩
  have hFG : Tendsto F atTop (𝓝 G) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨φ,hφ,hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨ν,hνD,hνzero,σ,hσ,hνlim⟩ := d.scalarCenteredLaw_subsequence_score_density_curve
      hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc (ns ∘ φ) hnsφ
    refine ⟨φ ∘ σ,?_⟩
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    have heq := hunique ν hνD hνzero
    have hh := hνlim f
    have he : (fun t : Icc (0:ℝ) d.T=>∫ x,f x ∂(ν t : Measure ℝ))=
        (fun t : Icc (0:ℝ) d.T=>∫ x,f x ∂(q t : Measure ℝ)) := by
      funext t
      rw [heq t t.property]
    rw [he] at hh
    convert hh using 1
    · funext n t
      dsimp [F]
      rw [d.scalarCenteredTimeLaw_of_mem hT _ lam hlam μ₀ t t.property]
    · rfl
  have hh := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hFG
  convert hh using 1
  · funext n t
    dsimp [F]
    rw [d.scalarCenteredTimeLaw_of_mem hT _ lam hlam μ₀ t t.property]
  · rfl

end OriginalLSVCoefficientValues
end
end LSV
