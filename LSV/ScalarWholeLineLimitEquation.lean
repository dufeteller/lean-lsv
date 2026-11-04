import LSV.OriginalScalarCenteredEquation
import LSV.ScalarCoefficientAlmostEverywhereError
import LSV.ScalarWeakEquationLimitTools

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Every narrowly convergent common subsequence of the actual scalar
curves satisfies the equation with the original coefficient. All coefficient
convergence estimates are derived from H1; no limit equation is assumed. -/
theorem scalarCenteredLaw_limit_weak_equation
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hlim : ∀ t∈Icc 0 d.T,
      Tendsto (fun n => d.scalarCenteredTimeLaw hT (σ n) lam hlam μ₀ t) atTop (𝓝 (q t)))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (β β' : ℝ → ℝ) (Kβ : NNReal) (hβ : LipschitzWith Kβ β) (hβ' : Continuous β')
    (hd : ∀ t,HasDerivAt β (β' t) t) (hβT : β d.T=0) :
    (∫ t in Icc 0 d.T,β' t*(∫ x,f x ∂(q t : Measure ℝ)))+
      (∫ t in Icc 0 d.T,β t*(∫ x,d.a (t,x)/2*(deriv (deriv f) x-deriv f x)
        ∂(q t : Measure ℝ)))+β 0*(∫ x,f x ∂(q 0 : Measure ℝ))=0 := by
  obtain ⟨hs,-,hbound,-⟩ := originalLocalVarianceApproximation_properties
    d.T d.amin d.amax K d.amin_pos d.amin_le_amax hK d.a D DD
    d.a_measurable hD hDD d.a_bounds hb hsec
  apply scalar_weak_equation_limit d.T hT.le
    (fun n => d.scalarCenteredTimeLaw hT (σ n) lam hlam μ₀) q
    (fun n => d.scalarCenteredTimeLaw_continuous hT (σ n) lam hlam μ₀) hq hlim
    (fun n => originalLocalVarianceApproximation d.T d.amin (σ n) d.a) d.a
    (fun n => (hs (σ n)).continuous.measurable) d.a_measurable
    (fun n t => (hs (σ n)).continuous.comp (continuous_const.prodMk continuous_id)) hc
    d.amax (d.amin_pos.le.trans d.amin_le_amax)
    (fun n t _ x => by
      rw [abs_of_pos (d.amin_pos.trans_le (hbound (σ n) (t,x)).1)]
      exact (hbound (σ n) (t,x)).2)
    (fun t ht x => by
      rw [abs_of_pos (d.amin_pos.trans_le (d.a_bounds t ht x).1)]
      exact (d.a_bounds t ht x).2) _ f hf hk β β' hβ.continuous hβ'
  · exact hσ.tendsto_atTop.eventually
      (d.scalarCenteredTimeLaw_eventual_weak_equation hT lam hlam μ₀
        f hf hk β β' Kβ hβ hβ' hd hβT)
  · intro R
    obtain ⟨e,-,-,herr,he⟩ := originalLocalVarianceApproximation_ae_spatial_error
      d.T d.amin d.amax K d.amin_pos d.amin_le_amax hK d.a D DD
      d.a_measurable hD hDD d.a_bounds hb hsec hc R
    exact ⟨fun n t => e (σ n) t,
      he.mono (fun _ ht => ht.comp hσ.tendsto_atTop),
      herr.mono (fun _ ht n => ht (σ n))⟩

/-- Whole-line scalar weak existence and a common approximating subsequence,
including the original initial probability. This constructs a PDE curve;
identification with the scalar SDE and uniqueness remain separate results. -/
theorem scalarCenteredLaw_exists_whole_line_weak_curve
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x))) :
    ∃ q : ℝ → ProbabilityMeasure ℝ, Continuous q ∧ q 0=μ₀.map Prod.fst ∧
      ∃ σ : ℕ → ℕ,StrictMono σ ∧
      (∀ f : ℝ →ᵇ ℝ,TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T) =>
          ∫ x,f x ∂(d.scalarCenteredLaw hT (σ n) lam hlam μ₀ t t.property : Measure ℝ))
        (fun t => ∫ x,f x ∂(q t : Measure ℝ)) atTop) ∧
      ∀ f : ℝ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ β β' : ℝ → ℝ,∀ Kβ : NNReal,LipschitzWith Kβ β → Continuous β' →
      (∀ t,HasDerivAt β (β' t) t) → β d.T=0 →
      (∫ t in Icc 0 d.T,β' t*(∫ x,f x ∂(q t : Measure ℝ)))+
      (∫ t in Icc 0 d.T,β t*(∫ x,d.a (t,x)/2*(deriv (deriv f) x-deriv f x)
        ∂(q t : Measure ℝ)))+β 0*(∫ x,f x ∂(q 0 : Measure ℝ))=0 := by
  obtain ⟨Q,σ,hσ,htests,hzero⟩ := d.scalarCenteredLaw_exists_common_curve hT lam hlam μ₀
  let q := fun t => Q (projIcc 0 d.T hT.le t)
  have hq : Continuous q := Q.continuous.comp continuous_projIcc
  have he (t : ℝ) (ht : t∈Icc 0 d.T) : q t=Q ⟨t,ht⟩ := by
    simp only [q,projIcc_of_mem _ ht]
  have hqzero : q 0=μ₀.map Prod.fst := by rw [he 0 ⟨le_rfl,hT.le⟩]; exact hzero
  have hlim : ∀ t∈Icc 0 d.T,
      Tendsto (fun n => d.scalarCenteredTimeLaw hT (σ n) lam hlam μ₀ t) atTop (𝓝 (q t)) := by
    intro t ht
    simp_rw [d.scalarCenteredTimeLaw_of_mem hT _ lam hlam μ₀ t ht,he t ht]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      (fun f => (htests f).tendsto_at ⟨t,ht⟩)
  refine ⟨q,hq,hqzero,σ,hσ,?_,?_⟩
  · intro f
    have hfun : (fun t : Icc (0:ℝ) d.T => ∫ x,f x ∂(q t : Measure ℝ))=
        (fun t => ∫ x,f x ∂(Q t : Measure ℝ)) := by
      funext t
      rw [he t t.property]
    rw [hfun]
    exact htests f
  · intro f hf hk β β' Kβ hβ hβ' hd hβT
    exact d.scalarCenteredLaw_limit_weak_equation hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
      q hq σ hσ hlim f hf hk β β' Kβ hβ hβ' hd hβT

end OriginalLSVCoefficientValues
end
end LSV
