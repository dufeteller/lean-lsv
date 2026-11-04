import LSV.ConstructedContinuousMomentFunctional
import LSV.Classical.ActualContinuousMoments

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- A chosen representative of the constructed moment limit, never an
additional limiting curve assumed in the data. -/
def continuousMoment (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hp : PeriodicXY φ g.initial.Lx g.initial.Ly) : ℝ → ℝ :=
  Classical.choose (S.actual_continuous_moment_limit hg L φ hφ hp)

theorem continuousMoment_spec (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hp : PeriodicXY φ g.initial.Lx g.initial.Ly) :
    ContinuousOn (S.continuousMoment hg L φ hφ hp) (Icc 0 g.T) ∧
    TendstoUniformlyOn (fun n => (S.trajectory (L.index n)).momentInterpolant φ)
      (S.continuousMoment hg L φ hφ hp) atTop (Icc 0 g.T) ∧
    S.continuousMoment hg L φ hφ hp =ᵐ[compactTimeMeasure g.T] S.densityMoment L φ ∧
    S.continuousMoment hg L φ hφ hp 0=densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ :=
  Classical.choose_spec (S.actual_continuous_moment_limit hg L φ hφ hp)

/-- The probability bound survives at EVERY time, including zero, rather
than merely almost every time of the occupation measure. -/
theorem continuousMoment_bound (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hp : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (K : ℝ) (hK : ∀ z ∈ fundamentalRectangle g.initial.Lx g.initial.Ly, |φ z| ≤ K)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) : |S.continuousMoment hg L φ hφ hp t| ≤ K := by
  have hc := ((S.continuousMoment_spec hg L φ hφ hp).2.1.tendsto_at ht).abs
  apply le_of_tendsto hc
  apply Filter.Eventually.of_forall
  intro n
  exact (S.trajectory (L.index n)).momentInterpolant_uniform_bound φ hφ K hK t

/-- Additivity of all limiting test moments follows from the SAME actual
finite laws and the SAME subsequence, with no separate measure choices. -/
theorem continuousMoment_add (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ ψ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly) (hpψ : PeriodicXY ψ g.initial.Lx g.initial.Ly)
    (hpSum : PeriodicXY (fun z => φ z+ψ z) g.initial.Lx g.initial.Ly)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    S.continuousMoment hg L (fun z => φ z+ψ z) (hφ.add hψ) hpSum t =
      S.continuousMoment hg L φ hφ hpφ t+S.continuousMoment hg L ψ hψ hpψ t := by
  have h1 := (S.continuousMoment_spec hg L φ hφ hpφ).2.1.tendsto_at ht
  have h2 := (S.continuousMoment_spec hg L ψ hψ hpψ).2.1.tendsto_at ht
  have h3 := (S.continuousMoment_spec hg L (fun z => φ z+ψ z) (hφ.add hψ) hpSum).2.1.tendsto_at ht
  have he : (fun n => (S.trajectory (L.index n)).momentInterpolant (fun z => φ z+ψ z) t) =
      (fun n => (S.trajectory (L.index n)).momentInterpolant φ t+(S.trajectory (L.index n)).momentInterpolant ψ t) := by
    funext n
    exact (S.trajectory (L.index n)).momentInterpolant_add φ ψ hφ hψ t
  rw [he] at h3
  exact tendsto_nhds_unique h3 (h1.add h2)

theorem continuousMoment_const_mul (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (c : ℝ) (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ)
    (hp : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (hpC : PeriodicXY (fun z => c*φ z) g.initial.Lx g.initial.Ly)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    S.continuousMoment hg L (fun z => c*φ z) (hφ.const_mul c) hpC t =
      c*S.continuousMoment hg L φ hφ hp t := by
  have h1 := (S.continuousMoment_spec hg L φ hφ hp).2.1.tendsto_at ht
  have h2 := (S.continuousMoment_spec hg L (fun z => c*φ z) (hφ.const_mul c) hpC).2.1.tendsto_at ht
  have he : (fun n => (S.trajectory (L.index n)).momentInterpolant (fun z => c*φ z) t) =
      (fun n => c*(S.trajectory (L.index n)).momentInterpolant φ t) := by
    funext n
    exact (S.trajectory (L.index n)).momentInterpolant_const_mul c φ t
  rw [he] at h2
  exact tendsto_nhds_unique h2 (h1.const_mul c)
/-- Positivity is inherited at every time from the common actual density. -/
theorem continuousMoment_nonnegative (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hp : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (hpos : ∀ z, 0 ≤ φ z) (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    0 ≤ S.continuousMoment hg L φ hφ hp t := by
  have hc := (S.continuousMoment_spec hg L φ hφ hp).2.1.tendsto_at ht
  apply ge_of_tendsto hc
  apply Filter.Eventually.of_forall
  intro n
  let s := S.trajectory (L.index n)
  rw [← s.momentStateDensity_pairing t φ]
  change 0 ≤ rectIntegral g.initial.Lx g.initial.Ly (fun x y => s.momentStateDensity t (x,y)*φ (x,y))
  rw [rectIntegral_eq_product_integral g.initial.Lx g.initial.Ly
    (fun z => s.momentStateDensity t z*φ z) ((s.momentStateDensity_smooth t).continuous.mul hφ)]
  exact integral_nonneg (fun z => mul_nonneg (s.momentStateDensity_positive t z).le (hpos z))

/-- Normalization holds at every time, including both endpoints. -/
theorem continuousMoment_one (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (hp : PeriodicXY (fun _ : ℝ × ℝ => (1:ℝ)) g.initial.Lx g.initial.Ly)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    S.continuousMoment hg L (fun _ => 1) continuous_const hp t=1 := by
  have hc := (S.continuousMoment_spec hg L (fun _ => 1) continuous_const hp).2.1.tendsto_at ht
  have he : (fun n => (S.trajectory (L.index n)).momentInterpolant (fun _ => 1) t) = (fun _ : ℕ => (1:ℝ)) := by
    funext n
    let s := S.trajectory (L.index n)
    rw [← s.momentStateDensity_pairing t (fun _ => 1)]
    simpa only [densityTestPairing,mul_one] using s.momentStateDensity_mass t
  rw [he] at hc
  exact tendsto_nhds_unique hc tendsto_const_nhds

end ClassicalSelectedFiniteDensitySequence
end
end LSV
