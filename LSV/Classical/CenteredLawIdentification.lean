import LSV.Classical.OriginalPeriodicExistence
import LSV.OriginalScalarCenteredLaw

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- The marginal appearing in the nonlinear construction is exactly the
independently constructed scalar law, not a second choice of scalar solution. -/
theorem scalarTorusLaw_eq_input (g : ClassicalPeriodicScalarCurve)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    g.scalarTorusLaw ⟨t,ht⟩ = g.input.weakLaw t := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun x : ℝ => ((x/g.initial.Lx : ℝ) : UnitAddCircle))
    ((volume.restrict (Icc 0 g.initial.Lx)).withDensity
      (fun x => ENNReal.ofReal (g.density.jet 0 (t,x)))) = _
  rw [g.initialLx]
  exact g.density.law t ht

/-- Recentering uses a Borel inverse, and its exceptional endpoint is
removed using absolute continuity of the scalar density on the cell. -/
theorem scalarTorusLaw_centered (g : ClassicalPeriodicScalarCurve)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    (g.scalarTorusLaw ⟨t,ht⟩).map
      (fun z => scalarCellRepresentative g.initial.Lx z-g.initial.Lx/2) =
        g.density.centeredLaw t ht := by
  apply ProbabilityMeasure.toMeasure_injective
  let P := fun x : ℝ => ((x/g.initial.Lx : ℝ) : UnitAddCircle)
  let R := fun z => scalarCellRepresentative g.initial.Lx z-g.initial.Lx/2
  have hP : Measurable P :=
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.div_const _)).measurable
  have hR : Measurable R := (scalarCellRepresentative_measurable _).sub_const _
  change Measure.map R (Measure.map P (g.scalarRectangleMeasure t)) = _
  rw [Measure.map_map hR hP]
  have hae : (R ∘ P) =ᵐ[g.scalarRectangleMeasure t]
      (fun x => x-g.initial.Lx/2) := by
    have he := (withDensity_absolutelyContinuous (volume.restrict (Icc 0 g.initial.Lx))
      (fun x => ENNReal.ofReal (g.q (t,x)))).ae_le
        (scalarCellRepresentative_inverse_ae g.initial.Lx g.initial.hLx)
    filter_upwards [he] with x hx
    change scalarCellRepresentative g.initial.Lx (P x)-g.initial.Lx/2 = _
    rw [hx]
    rfl
  rw [Measure.map_congr hae]
  change Measure.map (fun x => x-g.initial.Lx/2)
    ((volume.restrict (Icc 0 g.initial.Lx)).withDensity
      (fun x => ENNReal.ofReal (g.density.jet 0 (t,x)))) = _
  rw [g.initialLx]
  rfl

end ClassicalPeriodicScalarCurve

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Actual nonlinear law represented on the physical centred cell. No
continuity of the discontinuous representative at a seam is claimed. -/
def centeredLaw (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  (S.torusLawReal hg L t).map (centeredTorusRepresentative g.initial.Lx g.initial.Ly)

/-- The initial law is identified in physical coordinates, with the
endpoint seams removed under the actual initial density. -/
theorem centeredLaw_initial (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    (S.centeredLaw hg L 0 : Measure (ℝ × ℝ)) =
      Measure.map (fun z : ℝ × ℝ => (z.1-g.initial.Lx/2,z.2-g.initial.Ly/2))
        g.initialRectangleMeasure := by
  change Measure.map (centeredTorusRepresentative g.initial.Lx g.initial.Ly)
    (S.torusLawReal hg L 0 : Measure (UnitAddTorus (Fin 2))) = _
  rw [S.torusLawReal_initial_eq hg L]
  change Measure.map (centeredTorusRepresentative g.initial.Lx g.initial.Ly)
    (Measure.map (normalizedTorusPoint g.initial.Lx g.initial.Ly) g.initialRectangleMeasure) = _
  rw [Measure.map_map (centeredTorusRepresentative_measurable _ _)
    (normalizedTorusPoint_continuous _ _).measurable]
  apply Measure.map_congr
  have he := (withDensity_absolutelyContinuous (rectangleMeasure g.initial.Lx g.initial.Ly)
    (fun z => ENNReal.ofReal (g.initial.p z))).ae_le
      (torusRectangleRepresentative_inverse_ae g.initial.Lx g.initial.Ly
        g.initial.hLx g.initial.hLy)
  filter_upwards [he] with z hz
  dsimp only [Function.comp_apply,centeredTorusRepresentative]
  rw [hz]

/-- Calibration is preserved as an equality of measures on the common
space R, at every time, including the initial time. -/
theorem centeredLaw_price_marginal (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    (S.centeredLaw hg L t).map Prod.fst = g.density.centeredLaw t ht := by
  have he := congrArg (fun μ : ProbabilityMeasure UnitAddCircle =>
    (μ.map (fun z => scalarCellRepresentative g.initial.Lx z-g.initial.Lx/2) : Measure ℝ))
      (S.torusLawReal_price_marginal hg L t ht)
  have hR : Measurable (fun z => scalarCellRepresentative g.initial.Lx z-g.initial.Lx/2) :=
    (scalarCellRepresentative_measurable _).sub_const _
  change Measure.map _ (Measure.map _ _) = _ at he
  rw [Measure.map_map hR (measurable_pi_apply 0)] at he
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map Prod.fst (Measure.map (centeredTorusRepresentative g.initial.Lx g.initial.Ly)
    (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))) = _
  rw [Measure.map_map measurable_fst (centeredTorusRepresentative_measurable _ _)]
  exact he.trans (congrArg ProbabilityMeasure.toMeasure (g.scalarTorusLaw_centered t ht))

end ClassicalSelectedFiniteDensitySequence

namespace OriginalLSVCoefficientValues

/-- Specialization to the original coefficients: the price marginal is
the very same q_n previously constructed and estimated. -/
theorem original_centered_price_marginal (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (S : ClassicalSelectedFiniteDensitySequence (d.classicalScalarCurve hT n lam hlam μ₀))
    (L : S.StrongDensityLimit) (t : ℝ) (ht : t∈Icc 0 d.T) :
    (S.centeredLaw (d.classicalScalarCurve_profile hT n lam hlam μ₀) L t).map Prod.fst =
      d.scalarCenteredLaw hT n lam hlam μ₀ t ht :=
  S.centeredLaw_price_marginal (d.classicalScalarCurve_profile hT n lam hlam μ₀) L t ht

theorem original_centered_initial_law (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (S : ClassicalSelectedFiniteDensitySequence (d.classicalScalarCurve hT n lam hlam μ₀))
    (L : S.StrongDensityLimit) :
    S.centeredLaw (d.classicalScalarCurve_profile hT n lam hlam μ₀) L 0 =
      d.initialCenteredLaw n lam hlam μ₀ := by
  apply ProbabilityMeasure.toMeasure_injective
  exact S.centeredLaw_initial (d.classicalScalarCurve_profile hT n lam hlam μ₀) L

end OriginalLSVCoefficientValues
end
end LSV
