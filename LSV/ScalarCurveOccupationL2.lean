import LSV.ScalarMollifiedOccupationConvergence
import LSV.UniformL2MeasureDensity

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A narrowly continuous scalar Fokker--Planck probability curve with bounded
uniformly elliptic coefficient has a genuine Borel L1 and L2 occupation density.
The estimate holds for arbitrary initial probability laws, without moments.
The density and its sign are conclusions of the construction. -/
theorem scalar_curve_occupation_exists_L2_density
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (T amin amax : ℝ) (hT : 0<T) (hmin : 0<amin)
    (hb : ∀ t∈Icc 0 T,∀ x,amin≤a (t,x) ∧ a (t,x)≤amax)
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t∈Icc 0 T,(∫ x,f x ∂(q t : Measure ℝ))=(∫ x,f x ∂(q 0 : Measure ℝ))+
        ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ)) :
    ∃ p : ℝ × ℝ → ℝ, Measurable p ∧ (∀ z,0≤p z) ∧
      Integrable p ((volume.restrict (Ioc 0 T)).prod volume) ∧
      MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume) ∧
      scalarCurveOccupation T q hq=((volume.restrict (Ioc 0 T)).prod volume).withDensity
        (fun z => ENNReal.ofReal (p z)) ∧
      (∫ z,p z^2 ∂((volume.restrict (Ioc 0 T)).prod volume))≤(1/2+amax*T)/amin := by
  let μ := scalarCurveOccupation T q hq
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 T)).prod volume
  let f := fun n (z : ℝ × ℝ) => scalarMollifiedLaw n (q z.1) z.2
  have hf (n : ℕ) : MemLp (f n) 2 ν := scalarMollifiedLaw_spacetime_memLp_two q hq T n
  have hB (n : ℕ) : (∫ z,(f n z)^2 ∂ν)≤(1/2+amax*T)/amin := by
    apply (le_div_iff₀ hmin).mpr
    rw [mul_comm]
    exact (scalar_measure_mollified_uniform_L2 q hq a ha T amin amax hT hmin hb heq n).2
  obtain ⟨g,hgm,hg2,hg0,hgeq,hgb⟩ := exists_l2_density_of_uniform_l2_test_limit μ ν f hf
    ((1/2+amax*T)/amin) hB (scalar_mollified_occupation_test_tendsto T q hq)
  have hgi := l2_density_integrable_of_finite_measure μ ν g hgm hg0 hgeq
  let p := fun z => max (g z) 0
  have he : p=ᵐ[ν]g := hg0.mono (fun z hz => max_eq_left hz)
  have hpden : μ=ν.withDensity (fun z => ENNReal.ofReal (p z)) := by
    rw [hgeq]
    apply withDensity_congr_ae
    exact he.symm.mono (fun z hz => congrArg ENNReal.ofReal hz)
  refine ⟨p,hgm.max measurable_const,fun z => le_max_right _ _,hgi.congr he.symm,(memLp_congr_ae he).mpr hg2,hpden,?_⟩
  have hs : (fun z => p z^2)=ᵐ[ν](fun z => g z^2) := he.mono (fun z hz => congrArg (fun x : ℝ => x^2) hz)
  rw [integral_congr_ae hs]
  exact hgb

end
end LSV
