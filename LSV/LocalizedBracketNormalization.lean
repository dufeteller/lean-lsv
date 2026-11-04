import LSV.LocalizedVectorContinuousIntegral

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Pointwise normalization needs strict positivity, but no uniform bound. -/
theorem inverse_sqrt_square_energy (a:ℝ) (ha:0<a) : (Real.sqrt a)⁻¹^2*a=1 := by
  have hs:Real.sqrt a≠0:=ne_of_gt (Real.sqrt_pos.mpr ha)
  field_simp
  exact (Real.sq_sqrt ha.le).symm

/-- The same two normalization factors turn the original mixed density
into its correlation coefficient. -/
theorem inverse_sqrt_cross_energy (a b ρ:ℝ) (ha:0<a) (hb:0<b) :
    (Real.sqrt a)⁻¹*(Real.sqrt b)⁻¹*(ρ*Real.sqrt a*Real.sqrt b)=ρ := by
  field_simp [ne_of_gt (Real.sqrt_pos.mpr ha),ne_of_gt (Real.sqrt_pos.mpr hb)]

theorem correlation_bracket_density_psd (a b ρ:ℝ) (ha:0≤a) (hb:0≤b) (hρ:|ρ|≤1) :
    (ρ*Real.sqrt a*Real.sqrt b)^2≤a*b := by
  have hr:ρ^2≤1:=by nlinarith [sq_abs ρ,abs_nonneg ρ]
  calc
    (ρ*Real.sqrt a*Real.sqrt b)^2=ρ^2*(a*b):=by rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb];ring
    _≤1*(a*b):=mul_le_mul_of_nonneg_right hr (mul_nonneg ha hb)
    _=a*b:=one_mul _

namespace OriginalLSVCoefficientValues

/-- A genuine local martingale with a strictly positive absolutely
continuous bracket density. No integrand, global expected energy, or
normalizing integral is part of these data. -/
structure PositiveLocalBracketDriver (d:OriginalLSVCoefficientValues) (hT:0<d.T)
    [Fact ((0:ℝ)≤d.T)] {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)) where
  driver : Icc (0:ℝ) d.T→Ω→ℝ
  compensator : Icc (0:ℝ) d.T→Ω→ℝ
  density : Icc (0:ℝ) d.T→Ω→ℝ
  driver_continuous : ∀ω,Continuous (driver · ω)
  driver_zero : ∀ω,driver ⟨0,le_rfl,hT.le⟩ ω=0
  compensator_adapted : StronglyAdapted ℱ compensator
  compensator_continuous : ∀ω,Continuous (compensator · ω)
  compensator_monotone : ∀ω,Monotone (compensator · ω)
  compensator_zero : ∀ω,compensator ⟨0,le_rfl,hT.le⟩ ω=0
  driver_local : ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ driver μ
  square_local : ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ
    (fun t ω=>(driver t ω)^2-compensator t ω) μ
  density_progressive : IsStronglyProgressive ℱ density
  density_positive : ∀t ω,0<density t ω
  density_path_integrable : ∀ᵐω∂μ,
    IntegrableOn (fun s=>d.progressiveRealExtension hT.le density s ω) (Ioc 0 d.T)
  compensator_actual : ∀ᵐω∂μ,∀t,compensator t ω=
    d.bracketDensityPrimitive (d.progressiveRealExtension hT.le density) t ω

variable {d:OriginalLSVCoefficientValues} {hT:0<d.T} [Fact ((0:ℝ)≤d.T)]
  {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
  {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}

/-- The actual reciprocal square root of the given bracket density. -/
def PositiveLocalBracketDriver.normalizingIntegrand (L:d.PositiveLocalBracketDriver hT μ ℱ)
    (t:Icc (0:ℝ) d.T) (ω:Ω):ℝ := (Real.sqrt (L.density t ω))⁻¹

theorem PositiveLocalBracketDriver.normalizingIntegrand_progressive
    (L:d.PositiveLocalBracketDriver hT μ ℱ) : IsStronglyProgressive ℱ L.normalizingIntegrand := by
  intro t
  exact ((L.density_progressive t).measurable.sqrt.inv).stronglyMeasurable

theorem PositiveLocalBracketDriver.normalizing_energy
    (L:d.PositiveLocalBracketDriver hT μ ℱ) (s:ℝ) (ω:Ω) :
    (d.progressiveRealExtension hT.le L.normalizingIntegrand s ω)^2*
      d.progressiveRealExtension hT.le L.density s ω=1 :=
  inverse_sqrt_square_energy _ (L.density_positive _ _)

/-- Normalization supplies its own finite pathwise energy: it equals the
elapsed time exactly. It does not require inverse moments of the density. -/
def PositiveLocalBracketDriver.normalizedInput
    (L:d.PositiveLocalBracketDriver hT μ ℱ) : d.LocalBracketInput hT μ ℱ where
  driver:=L.driver
  compensator:=L.compensator
  integrand:=L.normalizingIntegrand
  density:=L.density
  driver_continuous:=L.driver_continuous
  driver_zero:=L.driver_zero
  compensator_adapted:=L.compensator_adapted
  compensator_continuous:=L.compensator_continuous
  compensator_monotone:=L.compensator_monotone
  compensator_zero:=L.compensator_zero
  driver_local:=L.driver_local
  square_local:=L.square_local
  integrand_progressive:=L.normalizingIntegrand_progressive
  density_progressive:=L.density_progressive
  density_nonnegative:=fun t ω=>(L.density_positive t ω).le
  path_energy:=by
    filter_upwards [L.density_path_integrable] with ω hω
    refine ⟨hω,?_⟩
    simp only [L.normalizing_energy]
    exact integrableOn_const (by simp [Real.volume_Ioc])
  compensator_actual:=L.compensator_actual

/-- After stopping, the genuine normalized diagonal compensator is the
actual stopped clock, including both endpoints of the horizon. -/
theorem PositiveLocalBracketDriver.normalized_stopped_energy
    (L:d.PositiveLocalBracketDriver hT μ ℱ) (σ:Ω→Icc (0:ℝ) d.T)
    (t:Icc (0:ℝ) d.T) (ω:Ω) :
    (∫s in Ioc 0 t.1,(d.progressiveRealExtension hT.le L.normalizingIntegrand s ω)^2*
      d.stoppedBracketDensity (d.progressiveRealExtension hT.le L.density) σ s ω)=
      (min t (σ ω)).1 := by
  rw [d.stoppedBracketDensity_weighted_primitive]
  unfold bracketDensityPrimitive
  simp only [L.normalizing_energy]
  simp [t.2.1,(σ ω).2.1]

/-- The normalized mixed compensator is the stopped integral of the same
correlation process appearing in the original driver density. -/
theorem PositiveLocalBracketDriver.normalized_stopped_cross_energy
    (L R:d.PositiveLocalBracketDriver hT μ ℱ)
    (ρ:Icc (0:ℝ) d.T→Ω→ℝ) (σ:Ω→Icc (0:ℝ) d.T)
    (t:Icc (0:ℝ) d.T) (ω:Ω) :
    (∫s in Ioc 0 t.1,d.progressiveRealExtension hT.le L.normalizingIntegrand s ω*
      d.progressiveRealExtension hT.le R.normalizingIntegrand s ω*
      d.stoppedBracketDensity (d.progressiveRealExtension hT.le
        (fun u ω=>ρ u ω*Real.sqrt (L.density u ω)*Real.sqrt (R.density u ω))) σ s ω)=
    d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) (min t (σ ω)) ω := by
  rw [←d.stoppedBracketDensity_primitive]
  unfold bracketDensityPrimitive
  apply integral_congr_ae
  apply ae_of_all
  intro s
  classical
  by_cases hs:s∈Iic (σ ω).1
  · simp only [stoppedBracketDensity,indicator_of_mem hs,progressiveRealExtension,PositiveLocalBracketDriver.normalizingIntegrand]
    exact inverse_sqrt_cross_energy _ _ _ (L.density_positive _ _) (R.density_positive _ _)
  · simp only [stoppedBracketDensity,indicator_of_notMem hs,mul_zero]

end OriginalLSVCoefficientValues
end
end LSV
