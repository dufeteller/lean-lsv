import LSV.ScalarCenteredWeakEquation

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The concrete centered scalar law, extended constantly beyond the time
interval. This extension is only used to write time integrals on R. -/
def scalarCenteredTimeLaw (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    ℝ → ProbabilityMeasure ℝ :=
  (d.scalarClassicalDensity hT n lam hlam μ₀).centeredTimeLaw

theorem scalarCenteredTimeLaw_of_mem (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    d.scalarCenteredTimeLaw hT n lam hlam μ₀ t=d.scalarCenteredLaw hT n lam hlam μ₀ t ht :=
  (d.scalarClassicalDensity hT n lam hlam μ₀).centeredTimeLaw_of_mem t ht

theorem scalarCenteredTimeLaw_continuous (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    Continuous (d.scalarCenteredTimeLaw hT n lam hlam μ₀) :=
  (d.scalarClassicalDensity hT n lam hlam μ₀).centeredTimeLaw_continuous

/-- The actual approximating equations tested in the same physical price
coordinate as the whole-line limit. Every fixed compact test is admissible
for all sufficiently large indices. No equation or limit law is supplied. -/
theorem scalarCenteredTimeLaw_eventual_weak_equation
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) (hβ' : Continuous β')
    (hd : ∀ t,HasDerivAt β (β' t) t) (hβT : β d.T=0) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in Icc 0 d.T, β' t*(∫ x,f x
        ∂(d.scalarCenteredTimeLaw hT n lam hlam μ₀ t : Measure ℝ)))+
      (∫ t in Icc 0 d.T, β t*(∫ x,originalLocalVarianceApproximation d.T d.amin n d.a (t,x)/2*
        (deriv (deriv f) x-deriv f x)
        ∂(d.scalarCenteredTimeLaw hT n lam hlam μ₀ t : Measure ℝ)))+
      β 0*(∫ x,f x ∂(d.scalarCenteredTimeLaw hT n lam hlam μ₀ 0 : Measure ℝ))=0 := by
  obtain ⟨R,_,hR⟩ := hk.isBounded.exists_pos_norm_lt
  have hz : ∀ x,R≤|x|→f x=0 := by
    intro x hx
    by_contra he
    have hh := hR x (subset_closure he)
    rw [Real.norm_eq_abs] at hh
    linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)] with n hn
  have hr : R<(d.scalarWeakInput hT n lam hlam μ₀).L/2 := by
    change R<(2*driftTorusRadius n)/2
    dsimp only [driftTorusRadius]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have he := (d.scalarClassicalDensity hT n lam hlam μ₀).centered_compact_weak_equation
    f hf R hz hr β β' K hβ hβ' hd hβT
  have ha : ∀ t x, (d.scalarWeakInput hT n lam hlam μ₀).a
      (t,x+(d.scalarWeakInput hT n lam hlam μ₀).L/2)=
        originalLocalVarianceApproximation d.T d.amin n d.a (t,x) := by
    intro t x
    change originalLocalVarianceApproximation d.T d.amin n d.a
      (t,x+(2*driftTorusRadius n)/2-driftTorusRadius n)=_
    rw [show x+(2*driftTorusRadius n)/2-driftTorusRadius n=x by ring]
  have ht : (d.scalarWeakInput hT n lam hlam μ₀).T=d.T := rfl
  simpa only [ha,ht,scalarCenteredTimeLaw] using he

end OriginalLSVCoefficientValues
end
end LSV
