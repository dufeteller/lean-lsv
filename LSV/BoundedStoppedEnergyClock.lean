import LSV.LocalizedLocalDriverCompatibility
import LSV.ContinuousMartingaleLipschitzClockFourth
import LSV.LocalizedIntegralInitialValue

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Bounded measurable diffusion integrands give continuous stopped energy
clocks with a deterministic speed bound, path by path. -/
theorem bounded_stopped_energy_clock
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T) {Ω : Type*}
    (F : ℝ→Ω→ℝ) (hF : ∀ω, Measurable (F · ω))
    (τ : Ω→Icc (0:ℝ) d.T) (D : ℝ) (hb : ∀s ω, |F s ω|≤D) :
    ∀ω, Continuous (fun t:Icc (0:ℝ) d.T => ∫s in Ioc 0 t.1,
      (F s ω)^2*d.stoppedBracketDensity (fun _ _=>1) τ s ω) ∧
      ∀u v:Icc (0:ℝ) d.T, u≤v →
        (∫s in Ioc 0 v.1,(F s ω)^2*d.stoppedBracketDensity (fun _ _=>1) τ s ω)-
        (∫s in Ioc 0 u.1,(F s ω)^2*d.stoppedBracketDensity (fun _ _=>1) τ s ω) ≤
          D^2*(v.1-u.1) := by
  intro ω
  let q := fun s => (F s ω)^2*d.stoppedBracketDensity (fun _ _=>1) τ s ω
  have hq (s) : 0≤q s ∧ q s≤D^2 := by
    have hh : (F s ω)^2≤D^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb s ω) 2
    by_cases hs : s∈Iic (τ ω).1
    · simpa only [q,stoppedBracketDensity,indicator_of_mem hs,mul_one] using ⟨sq_nonneg _,hh⟩
    · simp only [q,stoppedBracketDensity,indicator_of_notMem hs,mul_zero,le_refl,sq_nonneg,and_self]
  have hqm : Measurable q := by
    have he : q=(Iic (τ ω).1).indicator (fun s=>(F s ω)^2) := by
      funext s
      by_cases hs : s∈Iic (τ ω).1 <;> simp [q,stoppedBracketDensity,hs]
    rw [he]
    exact ((hF ω).pow_const 2).indicator measurableSet_Iic
  have hconst : IntegrableOn (fun _ : ℝ=>D^2) (Ioc 0 d.T) volume :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hqi : IntegrableOn q (Ioc 0 d.T) volume := by
    apply hconst.mono' hqm.aestronglyMeasurable
    exact ae_of_all _ (fun s=>by
      rw [Real.norm_of_nonneg (hq s).1]; exact (hq s).2)
  constructor
  · have hii := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hqi
    have hc : ContinuousOn (fun t=>∫s in 0..t,q s) (Icc 0 d.T) := by
      simpa only [uIcc_of_le hT] using
        intervalIntegral.continuousOn_primitive_interval' hii (a:=0) left_mem_uIcc
    convert hc.comp_continuous continuous_subtype_val (fun t=>t.2) using 1
    funext t
    exact (intervalIntegral.integral_of_le t.2.1).symm
  · intro u v huv
    have hiuv := hqi.mono_set (Ioc_subset_Ioc u.2.1 v.2.2)
    change d.bracketDensityPrimitive (fun s _=>q s) v ()-
      d.bracketDensityPrimitive (fun s _=>q s) u ()≤_
    rw [d.bracketDensityPrimitive_increment (fun s _=>q s) () hqi u v huv]
    calc
      (∫s in Ioc u.1 v.1,q s) ≤ ∫_s in Ioc u.1 v.1,D^2 :=
        integral_mono hiuv (integrableOn_const (by simp [Real.volume_Ioc])) (fun s=>(hq s).2)
      _ = D^2*(v.1-u.1) := by
        simp only [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr huv),smul_eq_mul]
        ring

/-- Genuine bounded-integrand pieces have fourth-increment estimates;
their martingale and compensator identities come from their certificates. -/
theorem LocalizedBracketIntegralPiece.fourth_increments_of_bound
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} [Fact ((0:ℝ)≤d.T)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F : ℝ→Ω→ℝ}
    {τ : Ω→Icc (0:ℝ) d.T} {B : Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (hB : d.LocalizedBracketIntegralPiece hT.le μ ℱ W F (fun _ _=>1) τ B)
    (D : ℝ) (hD : 0<D) (hb : ∀s ω, |F s ω|≤D)
    (s t : Icc (0:ℝ) d.T) (hst : s≤t) :
    Integrable (fun ω=>(B ω t-B ω s)^4) μ ∧
      (∫ω,(B ω t-B ω s)^4 ∂μ)≤8*D^4*(t.1-s.1)^2 := by
  have hclock := d.bounded_stopped_energy_clock hT.le F
    (fun ω=>hB.integral_property.integrand_measurable.comp (measurable_id.prodMk measurable_const)) τ D hb
  exact d.continuous_bounded_speed_clock_fourth_bound hT μ ℱ (fun u ω=>B ω u)
    (fun u ω=>∫r in Ioc 0 u.1,(F r ω)^2*d.stoppedBracketDensity (fun _ _=>1) τ r ω)
    hB.integral_martingale hB.integral_compensator (fun ω=>(B ω).continuous)
    (fun ω=>(hclock ω).1) hB.integral_property.initial_zero D hD
    (fun ω=>(hclock ω).2) s t hst

/-- The exact truncated diffusion pieces used in the Gaussian approximation
have a fourth-moment constant depending only on K, uniformly for ε≤1. -/
theorem LocalizedBracketIntegralPiece.clipped_diffusion_fourth_bound
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} [Fact ((0:ℝ)≤d.T)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {f : ℝ→Ω→ℝ}
    {τ : Ω→Icc (0:ℝ) d.T} {B : Ω→C(Icc (0:ℝ) d.T,ℝ)}
    {K ε : ℝ} (hK : 0≤K) (hε : ε≤1)
    (hB : d.LocalizedBracketIntegralPiece hT.le μ ℱ W
      (fun s ω=>Real.sqrt (clip K (f s ω-ε)+ε)) (fun _ _=>1) τ B)
    (s t : Icc (0:ℝ) d.T) (hst : s≤t) :
    Integrable (fun ω=>(B ω t-B ω s)^4) μ ∧
      (∫ω,(B ω t-B ω s)^4 ∂μ)≤8*(K+1)^2*(t.1-s.1)^2 := by
  have hpos : 0<K+1 := by linarith
  have hb : ∀r ω, |Real.sqrt (clip K (f r ω-ε)+ε)|≤Real.sqrt (K+1) := by
    intro r ω
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hh := (le_abs_self (clip K (f r ω-ε))).trans (clip_abs_le K _ hK)
    linarith
  have hpow : (Real.sqrt (K+1))^4=(K+1)^2 := by
    calc
      (Real.sqrt (K+1))^4=((Real.sqrt (K+1))^2)^2 := by ring
      _ = (K+1)^2 := by rw [Real.sq_sqrt hpos.le]
  simpa only [hpow] using hB.fourth_increments_of_bound (hT:=hT)
    (Real.sqrt (K+1)) (Real.sqrt_pos.mpr hpos) hb s t hst

end OriginalLSVCoefficientValues
end
end LSV
