import LSV.CompactAsymptoticTestModulus
import LSV.SpatialSmoothTestSeparation
import LSV.Classical.OriginalCompactTestTimeModulus
import LSV.Classical.OriginalUniformJointTightness
import LSV.Classical.OriginalPeriodicEntropyFamily

open MeasureTheory Set Filter Topology
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The actual joint laws of the family chosen before all extractions. -/
def periodicEntropyFamilyLaw (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) (t : ℝ) : ProbabilityMeasure (ℝ×ℝ) :=
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  (F.systems n).centeredLaw (d.classicalScalarCurve_profile hT n lam hlam μ₀) (F.limit n) t

theorem periodicEntropyFamilyLaw_compact_closure
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ))) :
    IsCompact (closure (range (fun nt : ℕ×Icc (0:ℝ) d.T=>
      d.periodicEntropyFamilyLaw hT lam hlam.le μ₀ nt.1 nt.2))) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply (d.classical_actual_joint_laws_isTight hT lam hlam μ₀ hi₀).subset
  rintro μ ⟨q,⟨nt,rfl⟩,rfl⟩
  let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
  exact ⟨nt.1,F.systems nt.1,F.limit nt.1,nt.2,nt.2.property,rfl⟩

/-- Any previously selected subsequence has a further subsequence with a
single continuous joint probability curve at ALL times. The small centred
tori need not have continuous laws. Initial convergence is proved from the
same periodised Gaussian data. -/
theorem periodicEntropyFamilyLaw_exists_common_subcurve
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (ζ : ℕ→ℕ) (hζ : StrictMono ζ) :
    ∃ q : C(Icc (0:ℝ) d.T,ProbabilityMeasure (ℝ×ℝ)),∃ σ : ℕ→ℕ,StrictMono σ ∧
      (∀ f : (ℝ×ℝ)→ᵇℝ,TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T)=>∫ x,f x
          ∂(d.periodicEntropyFamilyLaw hT lam hlam.le μ₀ (ζ (σ n)) t : Measure (ℝ×ℝ)))
        (fun t=>∫ x,f x ∂(q t : Measure (ℝ×ℝ))) atTop) ∧
      q ⟨0,le_rfl,hT.le⟩=μ₀ := by
  letI : MetricSpace (ProbabilityMeasure (ℝ×ℝ)):=TopologicalSpace.metrizableSpaceMetric _
  let K:=closure (range (fun nt : ℕ×Icc (0:ℝ) d.T=>
    d.periodicEntropyFamilyLaw hT lam hlam.le μ₀ nt.1 nt.2))
  have hk : IsCompact K:=d.periodicEntropyFamilyLaw_compact_closure hT lam hlam μ₀ hi₀
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp hk
  let Q : ℕ→Icc (0:ℝ) d.T→K:=fun n t=>
    ⟨d.periodicEntropyFamilyLaw hT lam hlam.le μ₀ (ζ n) t,subset_closure ⟨(ζ n,t),rfl⟩⟩
  let φ : K→SpatialSmoothCompactTest→ℝ:=fun μ f=>∫ x,f.1 x ∂(μ.1 : Measure (ℝ×ℝ))
  have hcφ : Continuous φ:=continuous_pi (fun f=>
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.1).comp continuous_subtype_val)
  have hiφ : Function.Injective φ:=by
    intro μ ν he
    apply Subtype.ext
    exact spatial_probability_eq_of_smooth_compact_moments μ.1 ν.1 (fun f=>congrFun he f)
  have hm : ∀ ε : ℝ,0<ε→∃ δ : ℝ,0<δ ∧ ∃ N : ℕ,
      ∀ n,N≤n→∀ s t,dist s t<δ→dist (Q n s) (Q n t)≤ε := by
    apply compact_asymptotic_modulus_of_separating_tests φ hcφ hiφ Q
    intro f
    obtain ⟨A,hA,N,hb⟩:=d.classical_actual_centered_smooth_test_time_modulus
      hT lam hlam μ₀ hi₀ f.1 f.2.1 f.2.2
    refine ⟨A,hA,N,?_⟩
    intro n hn s t
    let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
    have hh:=hb (ζ n) (hn.trans (hζ.id_le n)) (F.systems (ζ n)) (F.limit (ζ n))
      t t.property s s.property
    simpa only [φ,Q,periodicEntropyFamilyLaw,Subtype.dist_eq,Real.dist_eq] using hh
  obtain ⟨qK,σ,hσ,hu⟩:=asymptotic_arzela_ascoli Q hm
  let q : C(Icc (0:ℝ) d.T,ProbabilityMeasure (ℝ×ℝ)):=
    ⟨fun t=>(qK t).1,continuous_subtype_val.comp qK.continuous⟩
  have htests : ∀ f : (ℝ×ℝ)→ᵇℝ,TendstoUniformly
      (fun n (t : Icc (0:ℝ) d.T)=>∫ x,f x
        ∂(d.periodicEntropyFamilyLaw hT lam hlam.le μ₀ (ζ (σ n)) t : Measure (ℝ×ℝ)))
      (fun t=>∫ x,f x ∂(q t : Measure (ℝ×ℝ))) atTop := by
    intro f
    have hf : Continuous (fun μ : K=>∫ x,f x ∂(μ.1 : Measure (ℝ×ℝ))):=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_subtype_val
    exact (CompactSpace.uniformContinuous_of_continuous hf).comp_tendstoUniformly hu
  refine ⟨q,σ,hσ,htests,?_⟩
  have hz : Tendsto (fun n=>d.periodicEntropyFamilyLaw hT lam hlam.le μ₀ (ζ (σ n)) 0)
      atTop (𝓝 (q ⟨0,le_rfl,hT.le⟩)):=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      (fun f=>(htests f).tendsto_at ⟨0,le_rfl,hT.le⟩)
  have he0 (n : ℕ) : d.periodicEntropyFamilyLaw hT lam hlam.le μ₀ n 0=
      d.initialCenteredLaw n lam hlam.le μ₀:=
    d.original_centered_initial_law hT n lam hlam.le μ₀
      ((d.periodicEntropyFamily hT lam hlam.le μ₀).systems n)
      ((d.periodicEntropyFamily hT lam hlam.le μ₀).limit n)
  simp_rw [he0] at hz
  exact tendsto_nhds_unique hz ((d.initialCenteredLaw_tendsto lam hlam.le μ₀).comp (hζ.comp hσ).tendsto_atTop)

end OriginalLSVCoefficientValues
end
end LSV
