import LSV.WeightedDistribution
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.FiniteMeasure

open MeasureTheory Set Filter CompactlySupportedContinuousMap
open scoped Topology ENNReal RealInnerProductSpace CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SigmaCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The positive density measure of a locally integrable function is locally
finite; global integrability of the function is not required. -/
theorem locallyIntegrable_withDensity_finiteOnCompacts
    (ν : Measure X) [IsLocallyFiniteMeasure ν] (g : X → ℝ)
    (hg : LocallyIntegrable g ν) :
    IsFiniteMeasureOnCompacts (ν.withDensity (fun x => ENNReal.ofReal (g x))) := by
  constructor
  intro K hK
  rw [withDensity_apply _ hK.measurableSet]
  exact (hg.integrableOn_isCompact hK).lintegral_lt_top

/-- A locally integrable signed function representing a positive measure on
all compact continuous tests is its nonnegative density. Positivity and the
measure identity are consequences, not premises. -/
theorem density_of_compact_integral_identity
    (μ ν : Measure X) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (g : X → ℝ) (hgm : Measurable g) (hg : LocallyIntegrable g ν)
    (heq : ∀ φ : C_c(X,ℝ), (∫ x,g x*φ x ∂ν)=∫ x,φ x ∂μ) :
    (∀ᵐ x ∂ν,0≤g x) ∧ μ=ν.withDensity (fun x => ENNReal.ofReal (g x)) := by
  let νp := ν.withDensity (fun x => ENNReal.ofReal (g x))
  let νm := ν.withDensity (fun x => ENNReal.ofReal (-g x))
  letI : IsFiniteMeasureOnCompacts νp := locallyIntegrable_withDensity_finiteOnCompacts ν g hg
  letI : IsFiniteMeasureOnCompacts νm := locallyIntegrable_withDensity_finiteOnCompacts ν (-g) hg.neg
  letI : IsFiniteMeasureOnCompacts (μ+νm) := ⟨fun K hK => by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top,hK.measure_lt_top⟩⟩
  have hadd : μ+νm=νp := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro φ
    rw [integral_add_measure φ.integrable φ.integrable,← heq φ]
    have hp : (∫ x,φ x ∂νp)=∫ x,(ENNReal.ofReal (g x)).toReal*φ x ∂ν := by
      exact integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) φ
    have hm : (∫ x,φ x ∂νm)=∫ x,(ENNReal.ofReal (-g x)).toReal*φ x ∂ν := by
      exact integral_withDensity_eq_integral_toReal_smul hgm.neg.ennreal_ofReal
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) φ
    rw [hp,hm]
    have hgφ : Integrable (fun x => g x*φ x) ν := by
      simpa only [smul_eq_mul,coe_toContinuousMap] using hg.integrable_smul_right_of_hasCompactSupport φ.continuous φ.hasCompactSupport
    have hmφ : Integrable (fun x => (ENNReal.ofReal (-g x)).toReal*φ x) ν := by
      exact (integrable_withDensity_iff_integrable_smul₀' hgm.neg.ennreal_ofReal.aemeasurable
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp φ.integrable
    rw [← integral_add hgφ hmφ]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change g x*φ x+(ENNReal.ofReal (-g x)).toReal*φ x=(ENNReal.ofReal (g x)).toReal*φ x
      rw [ENNReal.toReal_ofReal',ENNReal.toReal_ofReal']
      by_cases hx : 0≤g x
      · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]; ring
      · rw [max_eq_right (le_of_not_ge hx),max_eq_left (neg_nonneg.mpr (le_of_not_ge hx))]; ring)
  have hm_le : νm≤νp := by
    rw [← hadd]
    intro S
    change νm S≤μ S+νm S
    exact le_add_left le_rfl
  have hs : νp ⟂ₘ νm := withDensity_ofReal_mutuallySingular hgm
  have hm0 : νm=0 := (Measure.MutuallySingular.self_iff νm).mp (hs.mono hm_le le_rfl)
  have hgn : ∀ᵐ x ∂ν,0≤g x := by
    have hz := (withDensity_eq_zero_iff hgm.neg.ennreal_ofReal.aemeasurable).mp hm0
    filter_upwards [hz] with x hx
    exact neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hx)
  exact ⟨hgn,by simpa only [hm0,add_zero] using hadd⟩

/-- A bounded quadratic functional on compact continuous tests constructs a
nonnegative L2 density for a measure. No density of the measure is assumed. -/
theorem exists_l2_density_of_compact_test_quadratic_bound
    (μ ν : Measure X) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (B : ℝ) (hb : ∀ φ : C_c(X,ℝ),2*(∫ x,φ x ∂μ)-(∫ x,(φ x)^2 ∂ν)≤B) :
    ∃ g : X → ℝ, Measurable g ∧ MemLp g 2 ν ∧ (∀ᵐ x ∂ν,0≤g x) ∧
      μ=ν.withDensity (fun x => ENNReal.ofReal (g x)) ∧ (∫ x,(g x)^2 ∂ν)≤B := by
  let test : C_c(X,ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun φ => φ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hm (φ : C_c(X,ℝ)) : MemLp (fun x => Real.sqrt (1:ℝ)*test φ x) 2 ν := by
    simpa [test] using
      (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport : MemLp φ 2 ν)
  let j := weightedTestMap (μ:=ν) (fun _ => 1) test hm
  let l := (integralPositiveLinearMap μ).toLinearMap
  have hn (φ : C_c(X,ℝ)) : ‖j φ‖^2=∫ x,(φ x)^2 ∂ν := by
    simpa [j,test] using weightedTestMap_norm_sq (μ:=ν) (fun _ => 1) test hm
      (ae_of_all _ (by norm_num)) φ
  have hQ (φ : C_c(X,ℝ)) : 2*l φ-‖j φ‖^2≤B := by
    rw [hn]
    exact hb φ
  obtain ⟨g,hg,he⟩ := mapped_weak_dissipation_identification j l ⟨B,by rintro _ ⟨φ,rfl⟩; exact hQ φ⟩
  have hi (φ : C_c(X,ℝ)) : (∫ x,g x*φ x ∂ν)=∫ x,φ x ∂μ := by
    have h := hg φ
    rw [L2.inner_def] at h
    change (∫ x,inner ℝ (g x) ((j φ) x) ∂ν)=∫ x,φ x ∂μ at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards [(hm φ).coeFn_toLp] with x hx
    change g x*φ x=((hm φ).toLp _) x*g x
    rw [hx]
    simp [test]
    ring
  have hgm : Measurable (fun x => g x) := (Lp.stronglyMeasurable g).measurable
  have hd := density_of_compact_integral_identity μ ν g hgm ((Lp.memLp g).locallyIntegrable (by norm_num)) hi
  refine ⟨g,hgm,Lp.memLp g,hd.1,hd.2,?_⟩
  have heB : ‖g‖^2≤B := he.trans_le (csSup_le (range_nonempty _) (by rintro _ ⟨φ,rfl⟩; exact hQ φ))
  have hsq : (∫ x,(g x)^2 ∂ν)=‖g‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by change (g x)^2=g x*g x; ring)
  exact hsq.trans_le heB

/-- Uniform L2 bounds survive distributional convergence to a measure as
an actual L2 density, even when the reference measure has infinite mass.
The limit is not assumed absolutely continuous. -/
theorem exists_l2_density_of_uniform_l2_test_limit
    (μ ν : Measure X) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (f : ℕ → X → ℝ) (hf : ∀ n,MemLp (f n) 2 ν)
    (B : ℝ) (hB : ∀ n,(∫ x,(f n x)^2 ∂ν)≤B)
    (hlim : ∀ φ : C_c(X,ℝ), Tendsto (fun n => ∫ x,f n x*φ x ∂ν)
      atTop (𝓝 (∫ x,φ x ∂μ))) :
    ∃ g : X → ℝ, Measurable g ∧ MemLp g 2 ν ∧ (∀ᵐ x ∂ν,0≤g x) ∧
      μ=ν.withDensity (fun x => ENNReal.ofReal (g x)) ∧ (∫ x,(g x)^2 ∂ν)≤B := by
  apply exists_l2_density_of_compact_test_quadratic_bound μ ν B
  intro φ
  have hφ : MemLp φ 2 ν := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hineq (n : ℕ) : 2*(∫ x,f n x*φ x ∂ν)-(∫ x,(φ x)^2 ∂ν)≤B := by
    have hprod := (hf n).integrable_mul hφ
    calc
      2*(∫ x,f n x*φ x ∂ν)-(∫ x,(φ x)^2 ∂ν)=
          ∫ x,2*(f n x*φ x)-(φ x)^2 ∂ν := by
        rw [integral_sub (f:=fun x => 2*(f n x*φ x)) (g:=fun x => (φ x)^2)
          (hprod.const_mul 2) hφ.integrable_sq,integral_const_mul]
      _ ≤ ∫ x,(f n x)^2 ∂ν := integral_mono
        ((hprod.const_mul 2).sub hφ.integrable_sq) (hf n).integrable_sq
        (fun x => by nlinarith [sq_nonneg (f n x-φ x)])
      _ ≤ B := hB n
  exact le_of_tendsto ((hlim φ).const_mul 2 |>.sub_const _) (Eventually.of_forall hineq)

/-- For a finite limiting measure, its constructed nonnegative L2 density
also belongs to L1. This is derived from the measure identity. -/
theorem l2_density_integrable_of_finite_measure
    (μ ν : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ) (hgm : Measurable g) (hg0 : ∀ᵐ x ∂ν,0≤g x)
    (heq : μ=ν.withDensity (fun x => ENNReal.ofReal (g x))) : Integrable g ν := by
  apply (lintegral_ofReal_ne_top_iff_integrable hgm.aestronglyMeasurable hg0).mp
  have hfinite := measure_ne_top μ univ
  rw [heq,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hfinite
  exact hfinite

/-- A pointwise nonnegative Borel representative of the constructed density.
Taking its positive part changes neither the measure nor its L2 energy. -/
theorem exists_nonnegative_l2_density_of_uniform_l2_test_limit
    (μ ν : Measure X) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (f : ℕ → X → ℝ) (hf : ∀ n,MemLp (f n) 2 ν)
    (B : ℝ) (hB : ∀ n,(∫ x,(f n x)^2 ∂ν)≤B)
    (hlim : ∀ φ : C_c(X,ℝ), Tendsto (fun n => ∫ x,f n x*φ x ∂ν)
      atTop (𝓝 (∫ x,φ x ∂μ))) :
    ∃ p : X → ℝ, Measurable p ∧ MemLp p 2 ν ∧ (∀ x,0≤p x) ∧
      μ=ν.withDensity (fun x => ENNReal.ofReal (p x)) ∧ (∫ x,(p x)^2 ∂ν)≤B := by
  obtain ⟨g,hgm,hg2,hg0,hgeq,hgB⟩ := exists_l2_density_of_uniform_l2_test_limit μ ν f hf B hB hlim
  let p := fun x => max (g x) 0
  have he : p=ᵐ[ν] g := hg0.mono (fun x hx => max_eq_left hx)
  have hmeas : Measurable p := hgm.max measurable_const
  refine ⟨p,hmeas,(memLp_congr_ae he).mpr hg2,fun x => le_max_right _ _,?_,?_⟩
  · exact hgeq.trans (withDensity_congr_ae (he.symm.fun_comp ENNReal.ofReal))
  · exact (integral_congr_ae (he.mono (fun x hx => congrArg (fun y => y^2) hx))).trans_le hgB

/-- Weak convergence of finite measures with uniformly L2-bounded densities
produces an L1 and L2 density for the limiting measure. This applies directly
to finite time-occupation measures. -/
theorem exists_l2_density_of_finiteMeasure_tendsto
    (ν : Measure X) [IsLocallyFiniteMeasure ν]
    (μn : ℕ → FiniteMeasure X) (μ : FiniteMeasure X)
    (hμ : Tendsto μn atTop (𝓝 μ))
    (f : ℕ → X → ℝ) (hf : ∀ n,MemLp (f n) 2 ν)
    (hf0 : ∀ n,∀ᵐ x ∂ν,0≤f n x)
    (hden : ∀ n,(μn n:Measure X)=ν.withDensity (fun x => ENNReal.ofReal (f n x)))
    (B : ℝ) (hB : ∀ n,(∫ x,(f n x)^2 ∂ν)≤B) :
    ∃ g : X → ℝ, Measurable g ∧ Integrable g ν ∧ MemLp g 2 ν ∧
      (∀ᵐ x ∂ν,0≤g x) ∧ (μ:Measure X)=ν.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      (∫ x,(g x)^2 ∂ν)≤B := by
  have hlim (φ : C_c(X,ℝ)) : Tendsto (fun n => ∫ x,f n x*φ x ∂ν)
      atTop (𝓝 (∫ x,φ x ∂(μ:Measure X))) := by
    have hh := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ φ.toBoundedContinuousFunction
    change Tendsto (fun n => ∫ x,φ x ∂(μn n:Measure X))
      atTop (𝓝 (∫ x,φ x ∂(μ:Measure X))) at hh
    have he (n : ℕ) : (∫ x,φ x ∂(μn n:Measure X))=∫ x,f n x*φ x ∂ν := by
      rw [hden n]
      exact integral_weighted_measure (f n) φ (hf n).aestronglyMeasurable.aemeasurable (hf0 n)
    simpa only [he] using hh
  obtain ⟨g,hgm,hg2,hg0,hgeq,hge⟩ := exists_l2_density_of_uniform_l2_test_limit
    (μ:Measure X) ν f hf B hB hlim
  exact ⟨g,hgm,l2_density_integrable_of_finite_measure (μ:Measure X) ν g hgm hg0 hgeq,
    hg2,hg0,hgeq,hge⟩

end
end LSV
