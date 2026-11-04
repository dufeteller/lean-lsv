import LSV.FourierMomentStrongCompactness

open MeasureTheory Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem time_interval_indicator_integrable (T : ℝ) (f : ℝ → ℝ)
    (hf : Integrable f (compactTimeMeasure T)) : Integrable ((Icc 0 T).indicator f) volume :=
  (show IntegrableOn f (Icc 0 T) volume from hf).integrable_indicator measurableSet_Icc

def L1TimeZeroExtension (T : ℝ) (u : Lp ℝ 1 (compactTimeMeasure T)) : Lp ℝ 1 (volume : Measure ℝ) :=
  (time_interval_indicator_integrable T u (L1.integrable_coeFn u)).toL1
    ((Icc 0 T).indicator u)

theorem L1TimeZeroExtension_isometry (T : ℝ) : Isometry (L1TimeZeroExtension T) := by
  apply Isometry.of_dist_eq
  intro u v
  unfold L1TimeZeroExtension
  rw [actual_toL1_distance]
  have he (t : ℝ) : |(Icc 0 T).indicator u t-(Icc 0 T).indicator v t|=
      (Icc 0 T).indicator (fun t => |u t-v t|) t := by
    by_cases ht : t ∈ Icc 0 T <;> simp [ht]
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc]
  simpa only [Real.dist_eq,compactTimeMeasure] using (L1.dist_eq_integral_dist u v).symm

/-- Extension of an actual integrable representative is the same L1
object as extension of its equivalence class. -/
theorem L1TimeZeroExtension_representative (T : ℝ) (f : ℝ → ℝ)
    (hf : Integrable f (compactTimeMeasure T)) :
    L1TimeZeroExtension T (hf.toL1 f)=
      (time_interval_indicator_integrable T f hf).toL1 ((Icc 0 T).indicator f) := by
  apply Lp.ext
  have hRep := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp hf.coeFn_toL1
  exact (time_interval_indicator_integrable T (hf.toL1 f) (L1.integrable_coeFn (hf.toL1 f))).coeFn_toL1.trans
    (hRep.trans (time_interval_indicator_integrable T f hf).coeFn_toL1.symm)

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def extendedFourierMomentL1 (n : ℕ) (nx ny : ℤ) (sine : Bool) : Lp ℝ 1 (volume : Measure ℝ) :=
  L1TimeZeroExtension g.T (S.fourierMomentL1 n nx ny sine)

theorem extended_fourier_moment_totallyBounded (hg : g.SmoothFactorTimeProfile)
    (nx ny : ℤ) (sine : Bool) :
    TotallyBounded (Set.range (fun n => S.extendedFourierMomentL1 n nx ny sine)) := by
  have hh := (S.fourier_moment_L1_totallyBounded hg nx ny sine).image
    (L1TimeZeroExtension_isometry g.T).uniformContinuous
  convert hh using 1
  ext x
  simp only [Set.mem_range,Set.mem_image,extendedFourierMomentL1]
  constructor
  · rintro ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩
  · rintro ⟨u,⟨n,rfl⟩,rfl⟩; exact ⟨n,rfl⟩

/-- The extended compact moment sequence really represents the moments of
pbar, including its zero temporal tails, up to the null endpoint t=0. -/
theorem extended_fourier_moment_representative (n : ℕ) (nx ny : ℤ) (sine : Bool) :
    S.extendedFourierMomentL1 n nx ny sine =ᵐ[volume]
      (fun t => densityTestPairing g.initial.Lx g.initial.Ly
        ((S.trajectory n).gridDensity t) (realFourierMode g.initial.Lx g.initial.Ly nx ny sine)) := by
  let s := S.trajectory n
  let φ := realFourierMode g.initial.Lx g.initial.Ly nx ny sine
  have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  have hrep : S.fourierMomentL1 n nx ny sine =ᵐ[compactTimeMeasure g.T] s.momentInterpolant φ :=
    (finiteJumpPath_interval_integrable g.T _ _ _).coeFn_toL1
  have hInd := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp hrep
  have hExt := (time_interval_indicator_integrable g.T (S.fourierMomentL1 n nx ny sine) (L1.integrable_coeFn (S.fourierMomentL1 n nx ny sine))).coeFn_toL1
  filter_upwards [hExt,hInd,h0] with t ht hi hn
  change S.extendedFourierMomentL1 n nx ny sine t= _
  change (L1TimeZeroExtension g.T (S.fourierMomentL1 n nx ny sine)) t= _
  unfold L1TimeZeroExtension
  rw [ht,hi]
  change (Icc 0 g.T).indicator (s.momentInterpolant φ) t = densityTestPairing _ _ (s.gridDensity t) φ
  have hmoment := s.gridDensity_moment_window φ t
  change densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) φ = _ at hmoment
  rw [hmoment]
  have htime : ((n+1:ℕ):ℝ)*(g.toScalarGrid (n+1) (Nat.succ_pos n)).tau=g.T :=
    g.total_grid_time (n+1) (Nat.succ_pos n)
  rw [htime]
  unfold zeroTimeWindow
  by_cases h : t ∈ Icc 0 g.T
  · have hoc : t ∈ Ioc 0 g.T := ⟨lt_of_le_of_ne h.1 (Ne.symm hn),h.2⟩
    simp [h,hoc]
  · have hoc : t ∉ Ioc 0 g.T := fun ht => h ⟨ht.1.le,ht.2⟩
    simp [h,hoc]
end SelectedFiniteDensitySequence
end
end LSV
