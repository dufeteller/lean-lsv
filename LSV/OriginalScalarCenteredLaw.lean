import LSV.ClassicalScalarLaw
import LSV.OriginalScalarClassicalFamily
import LSV.GaussianInitialNarrowConvergence

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarDensity
variable {d : SmoothPeriodicScalarInput} (g : ClassicalPeriodicScalarDensity d)

/-- Narrow continuity after recentering is proved from the density. It
does not follow by composing the circle law with its discontinuous Borel
representative at the join. -/
theorem centeredLaw_continuous :
    Continuous (fun t : Icc 0 d.T => g.centeredLaw t t.property) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  simp_rw [g.centeredLaw_integral _ _ _ f.continuous.stronglyMeasurable]
  have hc : Continuous (fun t : ℝ => ∫ x in Icc 0 d.L, g.jet 0 (t,x)*f (x-d.L/2)) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact (g.continuous 0).mul (f.continuous.comp (continuous_snd.sub continuous_const))
  exact hc.comp continuous_subtype_val

end ClassicalPeriodicScalarDensity

namespace OriginalLSVCoefficientValues

/-- The approximating scalar laws on the same physical space R, with
their exact densities on the centred cells. -/
def scalarCenteredLaw (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (t : ℝ) (ht : t∈Icc 0 d.T) : ProbabilityMeasure ℝ :=
  (d.scalarClassicalDensity hT n lam hlam μ₀).centeredLaw t ht

/-- Initial scalar law identification, including the common Gaussian
mollification and centering. There is no independently prescribed scalar
initial probability on the right-hand side. -/
theorem scalarCenteredLaw_initial (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    d.scalarCenteredLaw hT n lam hlam μ₀ 0 ⟨le_rfl,hT.le⟩=
      (d.initialCenteredLaw n lam hlam μ₀).map Prod.fst := by
  let D := d.initialData n lam hlam μ₀
  let q := d.scalarClassicalDensity hT n lam hlam μ₀
  have ht0 : (0:ℝ)∈Icc 0 (d.scalarWeakInput hT n lam hlam μ₀).T :=
    ⟨le_rfl,(d.scalarWeakInput hT n lam hlam μ₀).hT.le⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change (∫ x, f x ∂(q.centeredLaw 0 ht0 : Measure ℝ))=
    ∫ x, f x ∂Measure.map Prod.fst (d.initialCenteredLaw n lam hlam μ₀ : Measure (ℝ × ℝ))
  rw [q.centeredLaw_integral 0 ht0 _ f.continuous.stronglyMeasurable,
    integral_map_of_stronglyMeasurable measurable_fst f.continuous.stronglyMeasurable,
    d.initialCenteredLaw_density]
  have hshift : Measurable (fun z : ℝ × ℝ => (z.1-D.Lx/2,z.2-D.Ly/2)) := by fun_prop
  have hff : StronglyMeasurable (fun z : ℝ × ℝ => f z.1) :=
    (f.continuous.comp continuous_fst).stronglyMeasurable
  rw [integral_map_of_stronglyMeasurable hshift hff]
  change (∫ x in Icc 0 D.Lx, q.jet 0 (0,x)*f (x-D.Lx/2))=
    ∫ z, f (z.1-D.Lx/2) ∂(rectangleMeasure D.Lx D.Ly).withDensity
      (fun z => ENNReal.ofReal (D.p z))
  rw [integral_withDensity_ofReal _ _ D.sp.continuous.aemeasurable
    (ae_of_all _ (fun z => (D.pp z).le))]
  have hc : Continuous (fun z : ℝ × ℝ => D.p z*f (z.1-D.Lx/2)) :=
    D.sp.continuous.mul (f.continuous.comp (continuous_fst.sub continuous_const))
  unfold rectangleMeasure
  rw [← rectIntegral_eq_product_integral D.Lx D.Ly _ hc]
  unfold rectIntegral
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    change q.jet 0 (0,x)*f (x-D.Lx/2)=∫ y in Icc 0 D.Ly, D.p (x,y)*f (x-D.Lx/2)
    rw [integral_mul_const]
    congr 1
    exact q.initial x)

/-- Actual convergence of the scalar INITIAL laws to the price projection
of the original law. This closes the trace component only, not convergence
at positive times to the whole-line target diffusion. -/
theorem scalarCenteredLaw_initial_tendsto (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    Tendsto (fun n => d.scalarCenteredLaw hT n lam hlam μ₀ 0 ⟨le_rfl,hT.le⟩)
      atTop (𝓝 (μ₀.map Prod.fst)) := by
  simp_rw [d.scalarCenteredLaw_initial hT]
  exact (ProbabilityMeasure.continuous_map (f := Prod.fst) continuous_fst).continuousAt.tendsto.comp
    (d.initialCenteredLaw_tendsto lam hlam μ₀)

end OriginalLSVCoefficientValues
end
end LSV
