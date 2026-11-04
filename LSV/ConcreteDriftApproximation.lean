import LSV.CoefficientMollifierBounds
import LSV.MollifierApproximation

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- The book's zero extension in time, before convolution. Values outside
the original time interval therefore require no assumptions. -/
def extendedFactorDrift (T : ℝ) (b : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.1∈Icc 0 T then b z else 0

theorem extendedFactorDrift_measurable (T : ℝ) (b : ℝ × ℝ → ℝ) (hb : Measurable b) :
    Measurable (extendedFactorDrift T b) := by
  exact hb.piecewise (measurableSet_Icc.preimage measurable_fst) measurable_const

theorem extendedFactorDrift_growth (T : ℝ) (b : ℝ × ℝ → ℝ)
    (hgrowth : ∀ e : ℝ, 0<e → ∃ C : ℝ, 0≤C ∧
      ∀ t∈Icc 0 T, ∀ y, |b (t,y)|≤C*Real.exp (e*y^2)) :
    FactorSubGaussianGrowth (extendedFactorDrift T b) := by
  intro e he
  obtain ⟨C,hC,hbound⟩ := hgrowth e he
  refine ⟨C,hC,?_⟩
  intro t y
  by_cases ht : t∈Icc 0 T
  · simpa only [extendedFactorDrift,if_pos ht] using hbound t ht y
  · simp only [extendedFactorDrift,if_neg ht,abs_zero]
    positivity

theorem extendedFactorDrift_one_sided (T : ℝ) (b : ℝ × ℝ → ℝ)
    (Cd : ℝ) (hCd : 0≤Cd)
    (hdrift : ∀ t∈Icc 0 T, ∀ y, y*b (t,y)≤Cd*(1+y^2)) :
    ∀ t y, y*extendedFactorDrift T b (t,y)≤Cd*(1+y^2) := by
  intro t y
  by_cases ht : t∈Icc 0 T
  · simpa only [extendedFactorDrift,if_pos ht] using hdrift t ht y
  · simp only [extendedFactorDrift,if_neg ht,mul_zero]
    positivity

def coefficientKernelMeasure (n : ℕ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (lsvKernel n z))

instance coefficientKernelMeasure_probability (n : ℕ) :
    IsProbabilityMeasure (coefficientKernelMeasure n) := by
  constructor
  rw [coefficientKernelMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (lsvKernel_integrable n) (ae_of_all _ (lsvKernel_nonneg n)),lsvKernel_mass]
  norm_num

theorem coefficientKernelMeasure_factor_support (n : ℕ) :
    ∀ᵐ u ∂coefficientKernelMeasure n, |u.2|≤1 := by
  apply (ae_withDensity_iff ((lsvKernel_smooth n).continuous.measurable.ennreal_ofReal)).mpr
  apply ae_of_all
  intro u hu
  have hk : u∈Function.support (lsvKernel n) := by
    intro he
    exact hu (by simp [he])
  rw [lsvKernel,(lsvMollifierBump n).support_normed_eq] at hk
  have hnorm : ‖u‖<1/((n:ℝ)+1) := by simpa [lsvMollifierBump] using hk
  have hle : 1/((n:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by have hn := Nat.cast_nonneg (α:=ℝ) n; linarith)
  have hproj : |u.2|≤‖u‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le u
  exact hproj.trans (hnorm.le.trans hle)

def coefficientFactorCutoff (n : ℕ) : ContDiffBump (0:ℝ) where
  rIn := (n:ℝ)+1
  rOut := 2*((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by have hn : 0≤(n:ℝ) := Nat.cast_nonneg n; linarith

def cutOffFactorDrift (n : ℕ) (b : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  coefficientFactorCutoff n z.2*b z

def smoothedFactorDrift (n : ℕ) (b : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  lsvMollify n (cutOffFactorDrift n b)

theorem factorGrowth_locallyIntegrable (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hgrowth : FactorSubGaussianGrowth b) :
    LocallyIntegrable b volume := by
  obtain ⟨C,hC,hbound⟩ := hgrowth 1 (by norm_num)
  have hc : Continuous (fun z : ℝ × ℝ => C*Real.exp (z.2^2)) := by fun_prop
  apply hc.locallyIntegrable.mono hb.aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)] using hbound z.1 z.2)

theorem cutOffFactorDrift_locallyIntegrable (n : ℕ) (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hgrowth : FactorSubGaussianGrowth b) :
    LocallyIntegrable (cutOffFactorDrift n b) volume := by
  apply (factorGrowth_locallyIntegrable b hb hgrowth).mono
  · exact (((coefficientFactorCutoff n).continuous.measurable.comp measurable_snd).mul hb).aestronglyMeasurable
  · apply ae_of_all
    intro z
    change ‖coefficientFactorCutoff n z.2*b z‖≤‖b z‖
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (coefficientFactorCutoff n).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (coefficientFactorCutoff n).le_one

/-- The approximating drift is genuinely smooth in space and time even
though the original drift is only Borel and has no weak derivative. -/
theorem smoothedFactorDrift_smooth (n : ℕ) (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hgrowth : FactorSubGaussianGrowth b) :
    ContDiff ℝ ∞ (smoothedFactorDrift n b) :=
  (lsvKernel_compact n).contDiff_convolution_left (lsmul ℝ ℝ) (lsvKernel_smooth n)
    (cutOffFactorDrift_locallyIntegrable n b hb hgrowth)

theorem mollifiedFactorDrift_kernel_eq (n : ℕ) (b : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (t y : ℝ) :
    mollifiedFactorDrift (coefficientKernelMeasure n) b χ t y=
      lsvMollify n (fun z => χ z.2*b z) (t,y) := by
  rw [mollifiedFactorDrift,coefficientKernelMeasure,
    integral_withDensity_ofReal volume (lsvKernel n) (lsvKernel_smooth n).continuous.measurable.aemeasurable
      (ae_of_all _ (lsvKernel_nonneg n))]
  rfl

theorem smoothedFactorDrift_uniform_growth (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hgrowth : FactorSubGaussianGrowth b) :
    ∀ e : ℝ, 0<e → ∃ C : ℝ, 0≤C ∧ ∀ n t y,
      |smoothedFactorDrift n b (t,y)|≤C*Real.exp (e*y^2) := by
  have hh := mollifiedFactorDrift_uniform_growth coefficientKernelMeasure b
    (fun n => coefficientFactorCutoff n) hb
    (fun n => (coefficientFactorCutoff n).continuous.measurable)
    (fun n y => ⟨(coefficientFactorCutoff n).nonneg,(coefficientFactorCutoff n).le_one⟩)
    coefficientKernelMeasure_factor_support hgrowth
  simp only [mollifiedFactorDrift_kernel_eq] at hh
  exact hh

theorem smoothedFactorDrift_uniform_one_sided (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hgrowth : FactorSubGaussianGrowth b)
    (Cd : ℝ) (hCd : 0≤Cd) (hdrift : ∀ t y, y*b (t,y)≤Cd*(1+y^2)) :
    ∃ D : ℝ, 0≤D ∧ ∀ n t y, y*smoothedFactorDrift n b (t,y)≤D*(1+y^2) := by
  have hh := mollifiedFactorDrift_uniform_one_sided coefficientKernelMeasure b
    (fun n => coefficientFactorCutoff n) hb
    (fun n => (coefficientFactorCutoff n).continuous.measurable)
    (fun n y => ⟨(coefficientFactorCutoff n).nonneg,(coefficientFactorCutoff n).le_one⟩)
    coefficientKernelMeasure_factor_support hgrowth Cd hCd hdrift
  simp only [mollifiedFactorDrift_kernel_eq] at hh
  exact hh

/-- On each fixed factor compact, the cutoff has disappeared before
taking the mollifier limit. No continuity of the original drift is used. -/
theorem smoothedFactorDrift_eq_mollify (n : ℕ) (b : ℝ × ℝ → ℝ) (t y : ℝ)
    (hn : |y|≤(n:ℝ)) : smoothedFactorDrift n b (t,y)=lsvMollify n b (t,y) := by
  change lsvMollify n (fun z => coefficientFactorCutoff n z.2*b z) (t,y)=_
  rw [← mollifiedFactorDrift_kernel_eq]
  have hplain := mollifiedFactorDrift_kernel_eq n b (fun _ => 1) t y
  simp only [one_mul] at hplain
  rw [← hplain]
  apply integral_congr_ae
  filter_upwards [coefficientKernelMeasure_factor_support n] with u hu
  have hχ : coefficientFactorCutoff n (y-u.2)=1 := by
    apply (coefficientFactorCutoff n).one_of_mem_closedBall
    simp only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,coefficientFactorCutoff]
    exact (abs_sub y u.2).trans (by linarith)
  simp only [hχ,one_mul]

theorem smoothedFactorDrift_ae_tendsto (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hgrowth : FactorSubGaussianGrowth b) :
    ∀ᵐ z ∂volume, Tendsto (fun n => smoothedFactorDrift n b z) atTop (𝓝 (b z)) := by
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun n => lsvMollify n b z) atTop (𝓝 (b z)) := by
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ:=lsvMollifierBump) (K:=2) ?_ ?_ (factorGrowth_locallyIntegrable b hb hgrowth)
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall (fun n => by
        change 1/((n:ℝ)+1)≤2*(1/(2*((n:ℝ)+1)))
        have hn : (n:ℝ)+1≠0 := by positivity
        field_simp
        norm_num)
  filter_upwards [hlim] with z hz
  apply hz.congr'
  have hn : ∀ᶠ n : ℕ in atTop, |z.2|≤(n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |z.2|)
  filter_upwards [hn] with n hn
  exact (smoothedFactorDrift_eq_mollify n b z.1 z.2 hn).symm

/-- The smooth drift is zero uniformly in time outside a known factor
interval, leaving room for a smooth periodic join on a larger torus. -/
theorem smoothedFactorDrift_zero_outside (n : ℕ) (b : ℝ × ℝ → ℝ) (t y : ℝ)
    (hy : 2*((n:ℝ)+1)+1≤|y|) : smoothedFactorDrift n b (t,y)=0 := by
  change lsvMollify n (fun z => coefficientFactorCutoff n z.2*b z) (t,y)=_
  rw [← mollifiedFactorDrift_kernel_eq]
  apply integral_eq_zero_of_ae
  filter_upwards [coefficientKernelMeasure_factor_support n] with u hu
  have hχ : coefficientFactorCutoff n (y-u.2)=0 := by
    apply Function.notMem_support.mp
    rw [(coefficientFactorCutoff n).support_eq]
    simp only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,coefficientFactorCutoff]
    have hh : |y|≤|y-u.2|+|u.2| := by simpa only [sub_add_cancel] using abs_add_le (y-u.2) u.2
    linarith
  simp only [hχ,zero_mul,Pi.zero_apply]

end
end LSV
