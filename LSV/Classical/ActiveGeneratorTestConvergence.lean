import LSV.ActiveGeneratorTestConvergence
import LSV.Classical.GeneratorFluxIntegrability

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Continuous time-space tests are bounded on the actual cylinder. The
bound, integrability and pairing convergence are all derived internally. -/
theorem active_continuous_pairing_tendsto (g : ClassicalPeriodicScalarCurve)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F)
    (un : ℕ → (ℝ × ℝ) × ℝ → ℝ) (u : (ℝ × ℝ) × ℝ → ℝ)
    (hun : ∀ n, Integrable (un n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly))
    (hu : Integrable u (activeJointMeasure g.T g.initial.Lx g.initial.Ly))
    (hL1 : Tendsto (fun n => ∫ w, |un n w-u w| ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) :
    (∀ n, Integrable (fun w => F (w.1.1,(w.1.2,w.2))*un n w) (activeJointMeasure g.T g.initial.Lx g.initial.Ly)) ∧
    Integrable (fun w => F (w.1.1,(w.1.2,w.2))*u w) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Tendsto (fun n => ∫ w, F (w.1.1,(w.1.2,w.2))*un n w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)
      atTop (𝓝 (∫ w, F (w.1.1,(w.1.2,w.2))*u w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)) := by
  obtain ⟨C,hC,hbound⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly F hF
  have hb : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      |F (w.1.1,(w.1.2,w.2))| ≤ C :=
    (active_joint_ae_cylinder g.T g.initial.Lx g.initial.Ly).mono
      (fun w hw => hbound _ ⟨⟨hw.1.1.le,hw.1.2⟩,hw.2⟩)
  have hm : AEStronglyMeasurable (fun w : (ℝ × ℝ) × ℝ => F (w.1.1,(w.1.2,w.2))) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := (hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).aestronglyMeasurable
  refine ⟨fun n => (hun n).bdd_mul hm (by simpa only [Real.norm_eq_abs] using hb),
    hu.bdd_mul hm (by simpa only [Real.norm_eq_abs] using hb),?_⟩
  have hh := l1_test_integral_tendsto un u (fun w => F (w.1.1,(w.1.2,w.2))) C hun hu hm hC hb hL1
  simpa only [mul_comm] using hh

/-- Finite sums of continuous tests of the strongly identified fluxes can
be passed to the limit; integrability of every term is retained. -/
theorem active_flux_sum_pairing_tendsto (g : ClassicalPeriodicScalarCurve)
    {ι : Type*} (I : Finset ι) (F : ι → ℝ × (ℝ × ℝ) → ℝ) (hF : ∀ i ∈ I, Continuous (F i))
    (un : ι → ℕ → (ℝ × ℝ) × ℝ → ℝ) (u : ι → (ℝ × ℝ) × ℝ → ℝ)
    (hun : ∀ i ∈ I, ∀ n, Integrable (un i n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly))
    (hu : ∀ i ∈ I, Integrable (u i) (activeJointMeasure g.T g.initial.Lx g.initial.Ly))
    (hL1 : ∀ i ∈ I, Tendsto (fun n => ∫ w, |un i n w-u i w| ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) :
    (∀ n, Integrable (fun w => ∑ i ∈ I, F i (w.1.1,(w.1.2,w.2))*un i n w) (activeJointMeasure g.T g.initial.Lx g.initial.Ly)) ∧
    Integrable (fun w => ∑ i ∈ I, F i (w.1.1,(w.1.2,w.2))*u i w) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Tendsto (fun n => ∫ w, ∑ i ∈ I, F i (w.1.1,(w.1.2,w.2))*un i n w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)
      atTop (𝓝 (∫ w, ∑ i ∈ I, F i (w.1.1,(w.1.2,w.2))*u i w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)) := by
  have ht i hi := g.active_continuous_pairing_tendsto (F i) (hF i hi) (un i) (u i) (hun i hi) (hu i hi) (hL1 i hi)
  refine ⟨fun n => integrable_finsetSum I (fun i hi => (ht i hi).1 n),
    integrable_finsetSum I (fun i hi => (ht i hi).2.1),?_⟩
  have hsum := tendsto_finsetSum I (fun i hi => (ht i hi).2.2)
  have he (n : ℕ) := integral_finsetSum I (fun i hi => (ht i hi).1 n)
  have hlim := integral_finsetSum I (fun i hi => (ht i hi).2.1)
  simp_rw [he,hlim]
  exact hsum
end ClassicalPeriodicScalarCurve
end
end LSV
