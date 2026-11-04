import LSV.ScalarWholeLineResolvent
import LSV.ScalarResolventDensityTime

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The same concrete limiting law, density, subsequence and weak spatial
fields satisfy the resolvent-tested temporal equations. Their temporal
absolute continuity and tested square identities are derived from the
original coefficient assumptions. The explicit time field of a p is L2
and satisfies the integrated equation with the same initial law. No energy identity for the full spatial
norm is supplied or claimed here. -/
theorem scalarCenteredLaw_exists_resolvent_temporal_curve
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x))) :
    ∃ q : ℝ → ProbabilityMeasure ℝ, Continuous q ∧ q 0 = μ₀.map Prod.fst ∧
      ∃ p : ℝ × ℝ → ℝ, Measurable p ∧ (∀ z, 0 ≤ p z) ∧
      ∃ C : ℝ, 0 < C ∧
      (∀ t ∈ Ioc 0 d.T,
        volume.withDensity (fun x => ENNReal.ofReal (p (t,x))) = (q t : Measure ℝ) ∧
        Integrable (fun x => p (t,x)) ∧ (∫ x, p (t,x)) = 1 ∧
        (∀ᵐ x ∂volume, p (t,x) ≤ 1 + C * (1 + (1/t)^((1:ℝ)/2)))) ∧
      MemLp p 2 ((volume.restrict (Ioc 0 d.T)).prod volume) ∧
      MemLp (fun z => d.a z * p z) 2 ((volume.restrict (Ioc 0 d.T)).prod volume) ∧
      (∀ t ∈ Ioc 0 d.T,
        HasWeakScalarDerivative (scalarResolventPotential (q t)) (scalarResolventPotentialGradient (q t)) ∧
        HasWeakScalarDerivative (scalarResolventPotentialGradient (q t))
          (fun x => scalarResolventPotential (q t) x-p (t,x)) ∧
        MemLp (scalarResolventPotential (q t)) 2 volume ∧
        MemLp (scalarResolventPotentialGradient (q t)) 2 volume ∧
        MemLp (fun x => scalarResolventPotential (q t) x-p (t,x)) 2 volume) ∧
      HasScalarResolventTemporalTests q d.a d.T ∧
      HasScalarDensityResolventEvolution q d.a p d.T ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ f : ℝ →ᵇ ℝ, TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T) =>
          ∫ x, f x ∂(d.scalarCenteredLaw hT (σ n) lam hlam μ₀ t t.property : Measure ℝ))
        (fun t => ∫ x, f x ∂(q t : Measure ℝ)) atTop) ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t ∈ Icc 0 d.T,
      (∫ x, f x ∂(q t : Measure ℝ)) = (∫ x, f x ∂(μ₀.map Prod.fst : Measure ℝ)) +
        ∫ s in 0..t, (∫ x, d.a (s,x)/2 * (deriv (deriv f) x - deriv f x)
          ∂(q s : Measure ℝ)) := by
  obtain ⟨q, hq, hzero, p, hp, hpos, C, hC, hslice, hL2, hflux, hspatial,
      σ, hσ, hlim, heq⟩ :=
    d.scalarCenteredLaw_exists_resolvent_density_curve hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
  have htemporal : HasScalarResolventTemporalTests q d.a d.T := by
    apply scalar_resolvent_temporal_tests q hq d.a d.a_measurable d.T d.amax hT.le
      (d.amin_pos.le.trans d.amin_le_amax)
    · intro t ht x
      rw [abs_of_pos (d.amin_pos.trans_le (d.a_bounds t ht x).1)]
      exact (d.a_bounds t ht x).2
    · intro f hf hk t ht
      simpa only [hzero] using heq f hf hk t ht
  refine ⟨q, hq, hzero, p, hp, hpos, C, hC, hslice, hL2, hflux, hspatial,
    htemporal, ?_, σ, hσ, hlim, heq⟩
  apply scalar_density_resolvent_evolution q d.a p d.T hT.le d.a_measurable hp hpos
    (fun t ht => (hslice t ht).1) _ hflux htemporal
  intro t ht
  simpa [Function.comp_def, mul_comm] using (hslice t ht).2.1.mul_bdd
    (d.a_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (fun x => by
      change ‖d.a (t,x)‖ ≤ d.amax
      rw [Real.norm_eq_abs,abs_of_pos (d.amin_pos.trans_le (d.a_bounds t ⟨ht.1.le,ht.2⟩ x).1)]
      exact (d.a_bounds t ⟨ht.1.le,ht.2⟩ x).2))

end OriginalLSVCoefficientValues
end
end LSV
