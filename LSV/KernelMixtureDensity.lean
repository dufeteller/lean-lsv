import LSV.LocalKilledKernelDefectComparison
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Tonelli identifies the actual kernel composition with the mixture of
its jointly measurable densities. The identity is not assumed for the
transported measure. -/
theorem kernel_comp_eq_withDensity_mixture
    (κ : Kernel X Y) (q : Measure X) [SFinite q]
    (m : Measure Y) [SFinite m] (k : X×Y→ℝ≥0∞) (hk : Measurable k)
    (hκ : ∀x,κ x=m.withDensity (fun y=>k (x,y))) :
    κ∘ₘq=m.withDensity (fun y=>∫⁻x,k (x,y)∂q) := by
  ext D hD
  rw [Measure.bind_apply hD κ.aemeasurable,withDensity_apply _ hD]
  have he (x : X) : κ x D=∫⁻y in D,k (x,y)∂m := by
    rw [hκ x,withDensity_apply _ hD]
  simp_rw [he]
  exact lintegral_lintegral_swap hk.aemeasurable

/-- Finiteness of the true transported measure supplies product L1
integrability of a nonnegative real kernel density. No integrability of
its column sections is inserted as an extra assumption. -/
theorem kernel_real_density_product_integrable
    (κ : Kernel X Y) [IsFiniteKernel κ] (q : Measure X) [IsFiniteMeasure q]
    (m : Measure Y) [SFinite m] (k : X×Y→ℝ) (hk : Measurable k)
    (hk0 : ∀w,0≤k w)
    (hκ : ∀x,κ x=m.withDensity (fun y=>ENNReal.ofReal (k (x,y)))) :
    Integrable k (q.prod m) := by
  apply (lintegral_ofReal_ne_top_iff_integrable hk.aestronglyMeasurable
    (ae_of_all _ hk0)).mp
  have he : (∫⁻w,ENNReal.ofReal (k w)∂q.prod m)=(κ∘ₘq) univ := by
    rw [lintegral_prod _ hk.ennreal_ofReal.aemeasurable,
      Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
    apply lintegral_congr
    intro x
    rw [hκ x,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [he]
  exact measure_ne_top _ _

/-- A real, measurable, nonnegative, integrable density of the actual
transported measure, with no density of that measure in the premises.
Its formula is the ordinary integral of the true transition density. -/
theorem kernel_comp_real_mixture_density
    (κ : Kernel X Y) [IsFiniteKernel κ] (q : Measure X) [IsFiniteMeasure q]
    (m : Measure Y) [SFinite m] (k : X×Y→ℝ) (hk : Measurable k)
    (hk0 : ∀w,0≤k w)
    (hκ : ∀x,κ x=m.withDensity (fun y=>ENNReal.ofReal (k (x,y)))) :
    Measurable (fun y=>∫x,k (x,y)∂q) ∧
    (∀y,0≤∫x,k (x,y)∂q) ∧
    Integrable (fun y=>∫x,k (x,y)∂q) m ∧
    κ∘ₘq=m.withDensity (fun y=>ENNReal.ofReal (∫x,k (x,y)∂q)) := by
  have hi:=kernel_real_density_product_integrable κ q m k hk hk0 hκ
  refine ⟨hk.stronglyMeasurable.integral_prod_left'.measurable,
    fun y=>integral_nonneg (fun x=>hk0 (x,y)),hi.integral_prod_right,?_⟩
  rw [kernel_comp_eq_withDensity_mixture κ q m (fun w=>ENNReal.ofReal (k w))
    hk.ennreal_ofReal hκ]
  apply withDensity_congr_ae
  filter_upwards [hi.prod_left_ae] with y hy
  exact (ofReal_integral_eq_lintegral_ofReal hy (ae_of_all _ (fun x=>hk0 (x,y)))).symm

end
end LSV
