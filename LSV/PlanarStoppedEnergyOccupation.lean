import LSV.LocalizedVariableBracketEnergyIdentification
import LSV.LocalizedLocalDriverCompatibility
import LSV.PlanarKilledOccupationL1
import LSV.LocalizedBracketResidualMaximal

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The actual stopped-driver energy is the expected integral up to the
stopping time, for an arbitrary finite-energy integrand. -/
theorem stopped_unitClock_energy_eq
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (τ : Ω → Icc (0:ℝ) d.T) (hτ : Measurable τ) (F : ℝ→Ω→ℝ)
    (hF : MemLp (fun w:Ω×ℝ=>F w.2 w.1) 2
      (d.bracketEnergyMeasure μ (d.stoppedBracketDensity (fun _ _=>1) τ))) :
    (∫w, (F w.2 w.1)^2
      ∂d.bracketEnergyMeasure μ (d.stoppedBracketDensity (fun _ _=>1) τ)) =
      ∫ω, (∫s in Ioc 0 (τ ω).1, (F s ω)^2) ∂μ := by
  rw [d.bracketEnergyMeasure_square_integral_of_memLp μ _ F
    (d.stoppedBracketDensity_measurable _ measurable_const τ hτ)
    (ae_of_all _ (fun _ => indicator_nonneg (fun _ _=>by norm_num) _)) hF]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  have he := d.stoppedBracketDensity_weighted_primitive F (fun _ _=>1) τ
    ⟨d.T,hT,le_rfl⟩ ω
  simpa only [min_eq_right (show τ ω ≤ (⟨d.T,hT,le_rfl⟩ : Icc (0:ℝ) d.T) from (τ ω).2.2),
    bracketDensityPrimitive,mul_one] using he

/-- The isometry energy of two canonical diffusion coefficients equals
their square-difference integral against the very same killed occupation.
Both sides are genuine finite integrals, with their integrability supplied
by the integral certificate and the occupation estimate respectively. -/
theorem planar_stopped_energy_eq_killed_occupation
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ)
    (f g : ℝ × (ℝ×ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (henergy : MemLp (fun w:C(Icc (0:ℝ) d.T,ℝ×ℝ)×ℝ =>
      f (w.2,w.1 (scalarTimeClamp d.T hT w.2))-
      g (w.2,w.1 (scalarTimeClamp d.T hT w.2))) 2
      (d.bracketEnergyMeasure (P:Measure _)
        (d.stoppedBracketDensity (fun _ _=>1) (planarPathExit d.T hT R))))
    (hocc : Integrable (fun w => (f w-g w)^2)
      (planarKilledOccupation d.T hT P R ⟨d.T,hT,le_rfl⟩)) :
    (∫w:C(Icc (0:ℝ) d.T,ℝ×ℝ)×ℝ,
      (f (w.2,w.1 (scalarTimeClamp d.T hT w.2))-
        g (w.2,w.1 (scalarTimeClamp d.T hT w.2)))^2
      ∂d.bracketEnergyMeasure (P:Measure _)
        (d.stoppedBracketDensity (fun _ _=>1) (planarPathExit d.T hT R))) =
      ∫w, (f w-g w)^2 ∂planarKilledOccupation d.T hT P R ⟨d.T,hT,le_rfl⟩ := by
  rw [d.stopped_unitClock_energy_eq hT (P:Measure _) (planarPathExit d.T hT R)
    (planarPathExit_measurable d.T hT R)
    (fun s u => f (s,u (scalarTimeClamp d.T hT s))-g (s,u (scalarTimeClamp d.T hT s))) henergy]
  obtain ⟨_,he⟩ := planarKilledOccupation_integrable_primitive d.T hT P R
    ⟨d.T,hT,le_rfl⟩ (fun w => (f w-g w)^2) ((hf.sub hg).pow_const 2) hocc
  have hmin (u : C(Icc (0:ℝ) d.T,ℝ×ℝ)) :
      min d.T (planarPathExit d.T hT R u).1 =
        (planarPathExit d.T hT R u).1 := min_eq_right (planarPathExit d.T hT R u).2.2
  simpa only [hmin,planarPathCoefficientIntegral] using he.symm

/-- The maximal residual estimate now uses the occupation budget of the
same canonical path law. Finite bracket energy follows from the two genuine
integral certificates, rather than being assumed separately. -/
theorem planar_integral_pieces_residual_occupation
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ)
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ×ℝ) → ℝ)
    (f g : ℝ × (ℝ×ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (A B : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ))
    (hA : d.LocalizedBracketIntegralPiece hT.le (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) W
      (fun s u => f (s,u (scalarTimeClamp d.T hT.le s))) (fun _ _=>1)
      (planarPathExit d.T hT.le R) A)
    (hB : d.LocalizedBracketIntegralPiece hT.le (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) W
      (fun s u => g (s,u (scalarTimeClamp d.T hT.le s))) (fun _ _=>1)
      (planarPathExit d.T hT.le R) B)
    (hocc : Integrable (fun w => (f w-g w)^2)
      (planarKilledOccupation d.T hT.le P R ⟨d.T,hT.le,le_rfl⟩)) :
    Integrable (fun u => ‖A u-B u‖^2) (P:Measure _) ∧
      (∫u, ‖A u-B u‖^2 ∂(P:Measure _)) ≤
        4*(∫w, (f w-g w)^2 ∂planarKilledOccupation d.T hT.le P R ⟨d.T,hT.le,le_rfl⟩) := by
  have hτ : IsStoppingTime
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
      (fun u => (planarPathExit d.T hT.le R u : WithTop (Icc (0:ℝ) d.T))) := by
    intro t
    exact le_relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T) t _
      (planarPathExit_isStoppingTime d.T hT.le R t)
  obtain ⟨hi,hmax⟩ := hA.residual_maximal_energy (hT:=hT) hB hτ
  have he := d.planar_stopped_energy_eq_killed_occupation hT.le P R f g hf hg
    (hA.integral_property.integrand_memLp.sub hB.integral_property.integrand_memLp) hocc
  exact ⟨hi,hmax.trans_eq (congrArg (fun x : ℝ => 4*x) he)⟩

end OriginalLSVCoefficientValues
end
end LSV
