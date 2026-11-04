import LSV.OriginalConstructedScalarScores
import LSV.OriginalScalarCenteredLaw
import LSV.ScalarW11Pointwise

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarDensity
variable {d : SmoothPeriodicScalarInput} (g : ClassicalPeriodicScalarDensity d)

/-- A pointwise density bound obtained from the first absolute score moment.
The constant does not require a positive lower bound for the density. -/
theorem density_le_first_score (t x : ℝ) (ht : t∈Icc 0 d.T) (hx : x∈Icc 0 d.L) :
    g.jet 0 (t,x)≤1/d.L+∫ y in Icc 0 d.L,g.jet 0 (t,y)*|g.score (t,y)| := by
  have he : ∀ y,|g.jet 1 (t,y)|=g.jet 0 (t,y)*|g.score (t,y)| := by
    intro y
    rw [score,abs_div,abs_of_pos (g.positive t ht y)]
    field_simp [(g.positive t ht y).ne']
  have hh := scalar_interval_W11_bound (fun y => g.jet 0 (t,y)) (fun y => g.jet 1 (t,y))
    d.L x d.hL (g.smooth_space 0 t).continuous (g.smooth_space 1 t).continuous
    (g.spatial 0 t) hx
  simpa only [g.mass t ht,he] using hh

/-- A uniform bound on the physical cell gives domination by Lebesgue
measure after recentering. The map at the periodic join is handled exactly. -/
theorem centeredLaw_le_volume (t : ℝ) (ht : t∈Icc 0 d.T)
    (C : ℝ) (hb : ∀ x∈Icc 0 d.L,g.jet 0 (t,x)≤C) :
    (g.centeredLaw t ht : Measure ℝ)≤ENNReal.ofReal C • volume := by
  have hr : (g.rectangleLaw t ht : Measure ℝ)≤
      ENNReal.ofReal C • (volume.restrict (Icc 0 d.L)) := by
    change (volume.restrict (Icc 0 d.L)).withDensity
      (fun x => ENNReal.ofReal (g.jet 0 (t,x)))≤_
    rw [← withDensity_const]
    apply withDensity_mono
    exact (ae_restrict_mem measurableSet_Icc).mono
      (fun x hx => ENNReal.ofReal_le_ofReal (hb x hx))
  have hm : Measurable (fun x : ℝ => x-d.L/2) := measurable_id.sub_const _
  change Measure.map (fun x => x-d.L/2) (g.rectangleLaw t ht : Measure ℝ)≤_
  have hres : ENNReal.ofReal C • (volume.restrict (Icc 0 d.L))≤
      ENNReal.ofReal C • (volume : Measure ℝ) := by
    intro s
    change ENNReal.ofReal C * (volume.restrict (Icc 0 d.L)) s ≤
      ENNReal.ofReal C * volume s
    exact mul_le_mul_right (Measure.restrict_le_self s) _
  have he := Measure.map_mono (hr.trans hres) hm
  rw [Measure.map_smul _ hm.aemeasurable] at he
  have hv : Measure.map (fun x : ℝ => x-d.L/2) volume=volume := by
    simpa only [sub_eq_add_neg] using
      Measure.IsAddRightInvariant.map_add_right_eq_self (μ := (volume : Measure ℝ)) (-(d.L/2))
  simpa only [hv] using he

end ClassicalPeriodicScalarDensity
namespace OriginalLSVCoefficientValues

/-- Positive-time bounds of the actual centered scalar laws, uniform in
the torus, Gaussian smoothing parameter, and initial probability. They
are derived from the already constructed scores, not new assumptions. -/
theorem scalarCenteredLaw_uniform_volume_bound
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ × ℝ → ℝ) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x))) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,∀ lam : ℝ,∀ hlam : 0≤lam,
      ∀ μ₀ : ProbabilityMeasure (ℝ × ℝ),∀ t : ℝ,∀ ht : t∈Ioc 0 d.T,
      (d.scalarCenteredLaw hT n lam hlam μ₀ t ⟨ht.1.le,ht.2⟩ : Measure ℝ)≤
        ENNReal.ofReal (1+C*(1+(1/t)^((1:ℝ)/2))) • volume := by
  obtain ⟨C,hC,hscore⟩ := d.scalarClassicalDensity_uniform_scores hT K 1 hK zero_lt_one D DD hD hDD hb hsec
  refine ⟨C,hC,?_⟩
  intro n lam hlam μ₀ t ht
  let g := d.scalarClassicalDensity hT n lam hlam μ₀
  apply g.centeredLaw_le_volume t ⟨ht.1.le,ht.2⟩
  intro x hx
  have hpoint := g.density_le_first_score t x ⟨ht.1.le,ht.2⟩ hx
  have hs := hscore n lam hlam μ₀ t ht
  simp only [Real.rpow_one] at hs
  have hL : (1:ℝ)≤(d.scalarWeakInput hT n lam hlam μ₀).L := by
    change 1≤2*driftTorusRadius n
    dsimp only [driftTorusRadius]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hinv : 1/(d.scalarWeakInput hT n lam hlam μ₀).L≤1 :=
    (div_le_one (by linarith)).mpr hL
  exact hpoint.trans (add_le_add hinv hs)

end OriginalLSVCoefficientValues
end
end LSV
