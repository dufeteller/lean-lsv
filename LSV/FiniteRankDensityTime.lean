import LSV.ActualDensityUniformFamily

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A finite-rank spatial reconstruction from genuine density moments. -/
def finiteRankDensity {ι : Type*} (Lx Ly : ℝ) (I : Finset ι)
    (tests outputs : ι → ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i ∈ I, outputs i z*densityTestPairing Lx Ly p (tests i)

/-- The L1 bound for an actual finite sum of separated functions, with both
integrability and its product-measure integral proved by Fubini. -/
theorem finite_rank_product_L1 {ι : Type*} (I : Finset ι)
    (μ : Measure ℝ) (ν : Measure (ℝ × ℝ)) [SFinite μ] [SFinite ν]
    (f : ι → ℝ → ℝ) (b : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i ∈ I, Integrable (f i) μ) (hb : ∀ i ∈ I, Integrable (b i) ν) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => ∑ i ∈ I, f i w.1*b i w.2) (μ.prod ν) ∧
    (∫ w : ℝ × (ℝ × ℝ), |∑ i ∈ I, f i w.1*b i w.2| ∂(μ.prod ν)) ≤
      ∑ i ∈ I, (∫ t, |f i t| ∂μ)*(∫ z, |b i z| ∂ν) := by
  have hprod (i : ι) (hi : i ∈ I) := (hf i hi).mul_prod (hb i hi)
  have hsum := integrable_finsetSum I (fun i hi => hprod i hi)
  refine ⟨hsum,?_⟩
  have hsumAbs := integrable_finsetSum I (fun i hi => (hprod i hi).abs)
  have hh := integral_mono hsum.abs hsumAbs (fun w => Finset.abs_sum_le_sum_abs _ _)
  rw [integral_finsetSum I (fun i hi => (hprod i hi).abs)] at hh
  have he (i : ι) : (∫ w : ℝ × (ℝ × ℝ), |f i w.1*b i w.2| ∂(μ.prod ν))=
      (∫ t, |f i t| ∂μ)*(∫ z, |b i z| ∂ν) := by
    simp_rw [abs_mul]
    exact integral_prod_mul (fun t => |f i t|) (fun z => |b i z|)
  simpa only [he] using hh

/-- The temporal difference of a finite-rank reconstruction consists of
these same actual density moments, not separately supplied coefficients. -/
theorem finiteRankDensity_time_difference {ι : Type*} (Lx Ly : ℝ) (I : Finset ι)
    (tests outputs : ι → ℝ × ℝ → ℝ) (p : ℝ → ℝ × ℝ → ℝ) (t h : ℝ) (z : ℝ × ℝ) :
    finiteRankDensity Lx Ly I tests outputs (p (t+h)) z-
      finiteRankDensity Lx Ly I tests outputs (p t) z=
      ∑ i ∈ I, (densityTestPairing Lx Ly (p (t+h)) (tests i)-
        densityTestPairing Lx Ly (p t) (tests i))*outputs i z := by
  unfold finiteRankDensity
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

namespace SmoothPeriodicScalarCurve

/-- Strong L1 space-time temporal continuity of every fixed finite-rank
spatial reconstruction of the actual densities. Approximation of p by these
reconstructions remains to be proved, and is NOT a premise of this theorem. -/
theorem finite_rank_density_time_control (g : SmoothPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) {ι : Type*} (I : Finset ι)
    (tests outputs : ι → ℝ × ℝ → ℝ)
    (ht : ∀ i, Continuous (tests i)) (hb : ∀ i, Continuous (outputs i))
    (hp : ∀ i, PeriodicXY (tests i) g.initial.Lx g.initial.Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h →
      Integrable (fun w : ℝ × (ℝ × ℝ) =>
        finiteRankDensity g.initial.Lx g.initial.Ly I tests outputs (s.gridDensity (w.1+h)) w.2-
        finiteRankDensity g.initial.Lx g.initial.Ly I tests outputs (s.gridDensity w.1) w.2)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w : ℝ × (ℝ × ℝ),
        |finiteRankDensity g.initial.Lx g.initial.Ly I tests outputs (s.gridDensity (w.1+h)) w.2-
        finiteRankDensity g.initial.Lx g.initial.Ly I tests outputs (s.gridDensity w.1) w.2|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε+h*C := by
  let A : ι → ℝ := fun i => ∫ z, |outputs i z| ∂rectangleMeasure g.initial.Lx g.initial.Ly
  let W : ℝ := ∑ i ∈ I, A i
  have hA (i : ι) : 0 ≤ A i := integral_nonneg (fun _ => abs_nonneg _)
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => hA i)
  let ε0 := ε/(W+1)
  have hw : 0 < W+1 := by linarith
  have hε0 : 0 < ε0 := div_pos hε hw
  have heps : ε0*W ≤ ε := by
    have he : ε0*(W+1)=ε := div_mul_cancel₀ ε (ne_of_gt hw)
    nlinarith
  have hall (i : ι) := g.actual_density_moment_time_control hg R (tests i) (ht i) (hp i) ε0 hε0
  choose C hC hControl using hall
  let D : ℝ := ∑ i ∈ I, A i*C i
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => mul_nonneg (hA i) (hC i))
  refine ⟨D,hD,?_⟩
  have hAll : ∀ᶠ m : ℕ in atTop, ∀ i ∈ I,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ j : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c j))) ≤ R →
      ∀ h : ℝ, 0 ≤ h →
      Integrable (fun t => densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity (t+h)) (tests i)-
        densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) (tests i)) volume ∧
      (∫ t, |densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity (t+h)) (tests i)-
        densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) (tests i)|) ≤ ε0+h*C i :=
    (Filter.eventually_all_finset I).mpr (fun i _ => hControl i)
  filter_upwards [hAll] with m hm
  intro N hN κ hκ hκ1 s hpen h hh
  let f : ι → ℝ → ℝ := fun i t =>
    densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity (t+h)) (tests i)-
    densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) (tests i)
  have hc (i : ι) (hi : i ∈ I) := hm i hi N hN κ hκ hκ1 s hpen h hh
  have houtputs (i : ι) : Integrable (outputs i) (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    continuous_rect_integrable _ _ (fun x y => outputs i (x,y)) (hb i)
  obtain ⟨hi,hBound⟩ := finite_rank_product_L1 I volume (rectangleMeasure g.initial.Lx g.initial.Ly)
    f outputs (fun i hii => (hc i hii).1) (fun i _ => houtputs i)
  have hsum : (∑ i ∈ I, (∫ t, |f i t|)*A i) ≤ ε0*W+h*D := by
    calc
      _ ≤ ∑ i ∈ I, (ε0+h*C i)*A i :=
        Finset.sum_le_sum (fun i hii => mul_le_mul_of_nonneg_right (hc i hii).2 (hA i))
      _ = ∑ i ∈ I, (ε0*A i+h*(A i*C i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ε0*W+h*D := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hFinal := hBound.trans (hsum.trans (by linarith : ε0*W+h*D ≤ ε+h*D))
  simp_rw [finiteRankDensity_time_difference]
  exact ⟨hi,hFinal⟩
end SmoothPeriodicScalarCurve
end
end LSV
