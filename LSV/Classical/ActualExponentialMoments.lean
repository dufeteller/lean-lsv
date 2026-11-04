import LSV.ActualExponentialMoments
import LSV.Classical.ActualACTimeTest

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The endpoint Taylor expectations are exactly the finite spatial
moments of the actual law, rather than independent approximating data. -/
theorem actual_exponentialPartial_moment_sum (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (N : ℕ) (l t : ℝ) :
    (∫ z, exponentialPartial N (l*h z)
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))=
      ∑ k ∈ Finset.range N, (l^k/(Nat.factorial k : ℝ))*S.actualLawMoment hg L (h^k) t := by
  simp_rw [exponentialPartial_separable]
  have hi (k : ℕ) : Integrable (fun z => (l^k/(Nat.factorial k : ℝ))*(h z)^k)
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) := by
    exact ((continuous_const.mul (h.continuous.pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [integral_finsetSum _ (fun k _ => hi k)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_const_mul]
  rfl

/-- Convergence of endpoint exponential moments for the actual law is
proved from compactness and the Taylor majorant, with no assumed limit
of moments and no supplied integrability of the exponential. -/
theorem actual_exponentialPartial_moment_tendsto (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (l t : ℝ) (k : ℕ) :
    Integrable (fun z => Real.exp (l*h z))
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∧
    Tendsto (fun n => ∫ z, exponentialPartial (n+k) (l*h z)
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))) atTop
      (𝓝 (∫ z, Real.exp (l*h z)
        ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))) := by
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_const.mul h.continuous).continuousOn
  have hb : ∀ᵐ z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))), |l*h z|≤R :=
    ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,Pi.mul_apply] using hR z (mem_univ z))
  have hh := exponentialPartial_weighted_integral_tendsto
    (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) (fun z => l*h z) (fun _ => 1) R k
    (continuous_const.mul h.continuous).aestronglyMeasurable (integrable_const 1) hb
  simpa only [one_mul] using hh.2
end ClassicalSelectedFiniteDensitySequence
end
end LSV
