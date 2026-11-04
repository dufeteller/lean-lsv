import LSV.ScalarWeightedNarrowLimit

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Passage to the scalar weak equation, separated from the concrete
constructors so that their large density terms need not be unfolded by the
kernel. The concrete application below proves every assumption here. -/
theorem scalar_weak_equation_limit
    (T : ℝ) (hT : 0≤T)
    (μn : ℕ → ℝ → ProbabilityMeasure ℝ) (μ : ℝ → ProbabilityMeasure ℝ)
    (hμn : ∀ n,Continuous (μn n)) (hμ : Continuous μ)
    (hlim : ∀ t∈Icc 0 T,Tendsto (fun n => μn n t) atTop (𝓝 (μ t)))
    (An : ℕ → ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (hmn : ∀ n,Measurable (An n)) (hm : Measurable A)
    (hcn : ∀ n t,Continuous (fun x => An n (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 T),Continuous (fun x => A (t,x)))
    (B : ℝ) (hB : 0≤B)
    (hbn : ∀ n,∀ t∈Icc 0 T,∀ x,|An n (t,x)|≤B)
    (hb : ∀ t∈Icc 0 T,∀ x,|A (t,x)|≤B)
    (herr : ∀ R : ℝ,∃ e : ℕ → ℝ → ℝ,
      (∀ᵐ t ∂volume.restrict (Icc 0 T),Tendsto (fun n => e n t) atTop (𝓝 0)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),∀ n x,|x|≤R→|An n (t,x)-A (t,x)|≤e n t))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (β β' : ℝ → ℝ) (hβ : Continuous β) (hβ' : Continuous β')
    (heq : ∀ᶠ n : ℕ in atTop,
      (∫ t in Icc 0 T,β' t*(∫ x,f x ∂(μn n t : Measure ℝ)))+
      (∫ t in Icc 0 T,β t*(∫ x,An n (t,x)/2*(deriv (deriv f) x-deriv f x)
        ∂(μn n t : Measure ℝ)))+β 0*(∫ x,f x ∂(μn n 0 : Measure ℝ))=0) :
    (∫ t in Icc 0 T,β' t*(∫ x,f x ∂(μ t : Measure ℝ)))+
      (∫ t in Icc 0 T,β t*(∫ x,A (t,x)/2*(deriv (deriv f) x-deriv f x)
        ∂(μ t : Measure ℝ)))+β 0*(∫ x,f x ∂(μ 0 : Measure ℝ))=0 := by
  have hlimAE : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Tendsto (fun n => μn n t) atTop (𝓝 (μ t)) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun t ht => hlim t ht)
  obtain ⟨Cf,hCf⟩ := hf.continuous.bounded_above_of_compact_support hk
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous Cf hCf
  have htime := scalar_narrow_moment_time_integral_tendsto T μn μ hμn hlimAE F β' hβ'
  have hf₁ : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hf₂ : ContDiff ℝ ∞ (deriv (deriv f)) := hf₁.deriv'
  let g := fun x => (deriv (deriv f) x-deriv f x)/2
  have hgc : Continuous g := (hf₂.continuous.sub hf₁.continuous).div_const 2
  have hgk : HasCompactSupport g := by
    have he : g=(deriv (deriv f)-deriv f)*(fun _ : ℝ => (2:ℝ)⁻¹) := by
      funext x
      simp only [g,div_eq_mul_inv,Pi.mul_apply,Pi.sub_apply]
    rw [he]
    exact (hk.deriv.deriv.sub hk.deriv).mul_right
  obtain ⟨Cg,hCg⟩ := hgc.bounded_above_of_compact_support hgk
  let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hgc Cg hCg
  obtain ⟨R,_,hR⟩ := hgk.isBounded.exists_pos_norm_lt
  have hz : ∀ x,R≤|x|→G x=0 := by
    intro x hx
    by_contra he
    have hh := hR x (subset_closure he)
    rw [Real.norm_eq_abs] at hh
    linarith
  obtain ⟨e,he,her⟩ := herr R
  have hflux := scalar_weighted_time_integral_tendsto T μn μ hμn hμ hlimAE
    An A hmn hm hcn hc B hB hbn hb G R hz e he her β hβ
  have hga : ∀ a x,a*G x=a/2*(deriv (deriv f) x-deriv f x) := by
    intro a x
    change a*((deriv (deriv f) x-deriv f x)/2)=_
    ring
  simp_rw [hga] at hflux
  have hzero := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hlim 0 ⟨le_rfl,hT⟩)) F).const_mul (β 0)
  have hsum := (htime.add hflux).add hzero
  have htzero : Tendsto (fun n =>
      (∫ t in Icc 0 T,β' t*(∫ x,f x ∂(μn n t : Measure ℝ)))+
      (∫ t in Icc 0 T,β t*(∫ x,An n (t,x)/2*(deriv (deriv f) x-deriv f x)
        ∂(μn n t : Measure ℝ)))+β 0*(∫ x,f x ∂(μn n 0 : Measure ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.EventuallyEq.symm heq)
  exact tendsto_nhds_unique hsum htzero

end
end LSV
