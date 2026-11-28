import LSV.LocalMartingaleContinuousVersion

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- An indistinguishable adapted continuous version preserves the local
martingale property. The equality is on one event for every time, so it
also holds at the localizing stopping times. -/
theorem local_martingale_congr_indistinguishable
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact ((0 : ℝ) ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X Y : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hX : ProbabilityTheory.Locally (fun Z => Martingale Z ℱ μ) ℱ X μ)
    (hX0 : ∀ u, X ⊥ u = 0)
    (hYa : StronglyAdapted ℱ Y) (hYc : ∀ u, Continuous (Y · u))
    (heq : ∀ᵐ u ∂μ, ∀ t, Y t u = X t u) :
    ProbabilityTheory.Locally (fun Z => Martingale Z ℱ μ) ℱ Y μ := by
  obtain ⟨σ, hσ, hm, he, hS⟩ :=
    locally_martingale_exists_compact_stops μ ℱ X hX0 hX
  have hY0 : ∀ᵐ u ∂μ, Y ⊥ u = 0 :=
    heq.mono (fun u hu => (hu ⊥).trans (hX0 u))
  apply d.locally_martingale_of_compact_stops hT.le μ ℱ Y hY0 σ hσ hm
    (he.mono (fun u hu => by
      obtain ⟨N, hN⟩ := hu
      exact ⟨N, fun n hn => congrArg Subtype.val (hN n hn)⟩))
  intro n
  have hYs : StronglyAdapted ℱ (fun t u => Y (min t (σ n u)) u) := by
    have hh := hYa.stoppedProcess hYc (hσ n)
    convert hh using 1
    funext t u
    unfold stoppedProcess
    rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe]
  exact (hS n).congr hYs (fun t => heq.mono (fun u hu => (hu _).symm))

end OriginalLSVCoefficientValues
end
end LSV
