import LSV.OriginalScalarCenteredLaw
import LSV.CoordinatePeriodization
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Periodic replacement of a compactly supported scalar test. -/
def scalarPeriodizedTest (L : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  coordinatePeriodization L 1 f

theorem scalarPeriodizedTest_periodic (L : ℝ) (f : ℝ → ℝ) :
    Function.Periodic (scalarPeriodizedTest L f) L := by
  intro x
  simpa only [scalarPeriodizedTest,smul_eq_mul,mul_one] using coordinatePeriodization_translate L (1:ℝ) f x

theorem scalarPeriodizedTest_smooth (L R : ℝ) (hL : 0<L)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hz : ∀ x, R≤|x| → f x=0) :
    ContDiff ℝ ∞ (scalarPeriodizedTest L f) :=
  coordinatePeriodization_smooth L R hL (ContinuousLinearMap.id ℝ ℝ) 1 rfl f hf hz

/-- The replacement agrees with the test on a neighbourhood of every
point of the closed centred cell, so its derivatives agree there too. -/
theorem scalarPeriodizedTest_eventuallyEq (L R : ℝ) (hL : 0<L) (hR : R<L/2)
    (f : ℝ → ℝ) (hz : ∀ x, R≤|x| → f x=0) (x : ℝ) (hx : |x|≤L/2) :
    scalarPeriodizedTest L f =ᶠ[𝓝 x] f :=
  coordinatePeriodization_eventuallyEq L R hL (ContinuousLinearMap.id ℝ ℝ)
    1 rfl f hz x (by change |x|+R<L; linarith)

theorem scalar_periodic_deriv {f : ℝ → ℝ} {L : ℝ} (hp : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro x
  have he : (fun y => f (y+L))=f := funext hp
  have hd := congrArg (fun h : ℝ → ℝ => deriv h x) he
  simpa only [deriv_comp_add_const] using hd

theorem scalarPeriodizedTest_derivative_bounds (L R : ℝ) (hL : 0<L) (hR : R<L/2)
    (f : ℝ → ℝ) (hz : ∀ x, R≤|x| → f x=0) (C₁ C₂ : ℝ)
    (h₁ : ∀ x, |deriv f x|≤C₁) (h₂ : ∀ x, |deriv (deriv f) x|≤C₂) :
    (∀ x, |deriv (scalarPeriodizedTest L f) x|≤C₁) ∧
    (∀ x, |deriv (deriv (scalarPeriodizedTest L f)) x|≤C₂) := by
  have hp := scalarPeriodizedTest_periodic L f
  have hp₁ := scalar_periodic_deriv hp
  have hp₂ := scalar_periodic_deriv hp₁
  constructor
  · intro x
    obtain ⟨c,hc,_,he⟩ := periodic_value_centered (L/2) (by positivity)
      (deriv (scalarPeriodizedTest L f)) (by rwa [show 2*(L/2)=L by ring]) x
    rw [he,(scalarPeriodizedTest_eventuallyEq L R hL hR f hz c hc).deriv_eq]
    exact h₁ c
  · intro x
    obtain ⟨c,hc,_,he⟩ := periodic_value_centered (L/2) (by positivity)
      (deriv (deriv (scalarPeriodizedTest L f))) (by rwa [show 2*(L/2)=L by ring]) x
    rw [he,(scalarPeriodizedTest_eventuallyEq L R hL hR f hz c hc).deriv.deriv_eq]
    exact h₂ c

namespace ClassicalPeriodicScalarDensity
variable {d : SmoothPeriodicScalarInput} (q : ClassicalPeriodicScalarDensity d)

/-- Compact tests on R have the same temporal modulus on every sufficiently
large torus. No moment of the initial law and no lower bound on q enter. -/
theorem centered_compact_moment_time_bound (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (R : ℝ) (hz : ∀ x, R≤|x| → f x=0) (hR : R<d.L/2)
    (amax C₁ C₂ : ℝ) (ha : ∀ z, d.a z≤amax)
    (h₁ : ∀ x, |deriv f x|≤C₁) (h₂ : ∀ x, |deriv (deriv f) x|≤C₂)
    (s t : ℝ) (hs : s∈Icc 0 d.T) (ht : t∈Icc 0 d.T) :
    |(∫ x, f x ∂(q.centeredLaw t ht : Measure ℝ))-
      (∫ x, f x ∂(q.centeredLaw s hs : Measure ℝ))|≤amax/2*(C₂+C₁)*|t-s| := by
  let F := scalarPeriodizedTest d.L f
  let G := fun x => F (x-d.L/2)
  have hF : ContDiff ℝ ∞ F := scalarPeriodizedTest_smooth d.L R d.hL f hf hz
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_id.sub contDiff_const)
  have hp : Function.Periodic G d.L := by
    intro x
    change F (x+d.L-d.L/2)=F (x-d.L/2)
    rw [show x+d.L-d.L/2=(x-d.L/2)+d.L by ring]
    exact scalarPeriodizedTest_periodic d.L f (x-d.L/2)
  obtain ⟨hF₁,hF₂⟩ := scalarPeriodizedTest_derivative_bounds d.L R d.hL hR f hz C₁ C₂ h₁ h₂
  have hG₁ : ∀ x, |deriv G x|≤C₁ := by
    intro x
    simpa only [G,deriv_comp_sub_const] using hF₁ (x-d.L/2)
  have hG₂ : ∀ x, |deriv (deriv G) x|≤C₂ := by
    intro x
    have hd : deriv G=(fun y => deriv F (y-d.L/2)) :=
      funext (fun y => deriv_comp_sub_const F (d.L/2) y)
    rw [hd,deriv_comp_sub_const]
    exact hF₂ (x-d.L/2)
  have he (u : ℝ) (hu : u∈Icc 0 d.T) :
      (∫ x in Icc 0 d.L, q.jet 0 (u,x)*G x)=∫ x, f x ∂(q.centeredLaw u hu : Measure ℝ) := by
    rw [q.centeredLaw_integral u hu f hf.continuous.stronglyMeasurable]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    change q.jet 0 (u,x)*G x=q.jet 0 (u,x)*f (x-d.L/2)
    congr 1
    exact (scalarPeriodizedTest_eventuallyEq d.L R d.hL hR f hz (x-d.L/2)
      (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)).eq_of_nhds
  have hb := q.moment_time_bound G hG hp amax C₁ C₂ ha hG₁ hG₂ s t hs ht
  rwa [he t ht,he s hs] at hb

end ClassicalPeriodicScalarDensity

namespace OriginalLSVCoefficientValues

theorem scalarWeakInput_upper_bound (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (z : ℝ × ℝ) :
    (d.scalarWeakInput hT n lam hlam μ₀).a z≤d.amax := by
  exact (joinedCoefficientApproximation_bounds n (extendedFactorDiffusion d.T d.amin d.a)
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable)
    d.amin d.amax d.amin ⟨le_rfl,d.amin_le_amax⟩
    (local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds)
    z.1 (z.2-driftTorusRadius n)).2

/-- Uniform equicontinuity, tested against any fixed smooth compact test,
for the actual scalar approximations on R. The constant and the threshold
index are constructed and are independent of the initial probability. -/
theorem scalarCenteredLaw_compact_test_uniform_modulus (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, ∀ lam : ℝ, ∀ hlam : 0≤lam,
      ∀ μ₀ : ProbabilityMeasure (ℝ × ℝ), ∀ s t : ℝ,
      ∀ hs : s∈Icc 0 d.T, ∀ ht : t∈Icc 0 d.T,
      |(∫ x, f x ∂(d.scalarCenteredLaw hT n lam hlam μ₀ t ht : Measure ℝ))-
        (∫ x, f x ∂(d.scalarCenteredLaw hT n lam hlam μ₀ s hs : Measure ℝ))|≤C*|t-s| := by
  obtain ⟨R,hR,hRb⟩ := hk.isBounded.exists_pos_norm_lt
  have hz : ∀ x, R≤|x| → f x=0 := by
    intro x hx
    by_contra hne
    have hm : x∈tsupport f := subset_closure hne
    have hb := hRb x hm
    simpa only [Real.norm_eq_abs,not_lt.mpr hx] using hb
  have hf₁ : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hf₂ : ContDiff ℝ ∞ (deriv (deriv f)) := hf₁.deriv'
  obtain ⟨C₁,h₁⟩ := hf₁.continuous.bounded_above_of_compact_support hk.deriv
  obtain ⟨C₂,h₂⟩ := hf₂.continuous.bounded_above_of_compact_support hk.deriv.deriv
  have hC₁ : 0≤C₁ := (norm_nonneg _).trans (h₁ 0)
  have hC₂ : 0≤C₂ := (norm_nonneg _).trans (h₂ 0)
  have hamax : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  refine ⟨d.amax/2*(C₂+C₁),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)] with n hn
  intro lam hlam μ₀ s t hs ht
  apply (d.scalarClassicalDensity hT n lam hlam μ₀).centered_compact_moment_time_bound
    f hf R hz _ d.amax C₁ C₂
    (d.scalarWeakInput_upper_bound hT n lam hlam μ₀)
    (fun x => by simpa only [Real.norm_eq_abs] using h₁ x)
    (fun x => by simpa only [Real.norm_eq_abs] using h₂ x) s t hs ht
  change R<(2*driftTorusRadius n)/2
  dsimp only [driftTorusRadius]
  linarith [Nat.cast_nonneg (α := ℝ) n]

end OriginalLSVCoefficientValues
end
end LSV
