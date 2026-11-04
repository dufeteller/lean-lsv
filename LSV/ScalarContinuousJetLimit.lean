import LSV.ScalarSmoothedCompactness
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- Continuous extension by projection onto the closed cylinder. No smooth
extension across its boundary is asserted by this definition. -/
def extendScalarCylinder (d : SmoothPeriodicScalarInput)
    (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ) (tx : ℝ × ℝ) : ℝ :=
  f (projIcc 0 d.T d.hT.le tx.1,projIcc 0 d.L d.hL.le tx.2)

theorem extendScalarCylinder_continuous (d : SmoothPeriodicScalarInput)
    (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ) : Continuous (d.extendScalarCylinder f) := by
  exact f.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))

theorem extendScalarCylinder_eq (d : SmoothPeriodicScalarInput)
    (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ) (t x : ℝ)
    (ht : t∈Icc 0 d.T) (hx : x∈Icc 0 d.L) :
    d.extendScalarCylinder f (t,x)=f (⟨t,ht⟩,⟨x,hx⟩) := by
  simp only [extendScalarCylinder,projIcc_of_mem _ ht,projIcc_of_mem _ hx]

theorem compactSmoothedJet_slice_uniform_limit (d : SmoothPeriodicScalarInput)
    (n : ℕ) (σ : ℕ → ℕ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) f atTop)
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    TendstoUniformlyOn (fun m x => d.smoothedDensity
      ((scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
        (scalarSmoothingRadius_pos d.hL (σ m))).iterDerivative n) t x)
      (fun x => d.extendScalarCylinder f (t,x)) atTop (Icc 0 d.L) := by
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  have h := hlim.comp (fun x : Icc 0 d.L => (⟨t,ht⟩,x))
  have he : (fun x : Icc 0 d.L => d.extendScalarCylinder f (t,x))=
      (fun x : Icc 0 d.L => f (⟨t,ht⟩,x)) := by
    funext x
    exact d.extendScalarCylinder_eq f t x ht x.property
  change TendstoUniformly (fun m (x : Icc 0 d.L) => d.compactSmoothedJet n (σ m) (⟨t,ht⟩,x))
    (fun x : Icc 0 d.L => d.extendScalarCylinder f (t,x)) atTop
  rw [he]
  exact h

/-- Spatial differentiation survives the common uniform extraction.
The conclusion concerns the genuine derivatives of the limit functions,
not only their distributional derivatives. -/
theorem uniformScalarJet_hasDerivAt_space (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (n : ℕ) (t x : ℝ) (ht : t∈Icc 0 d.T) (hx : x∈Ioo 0 d.L) :
    HasDerivAt (fun y => d.extendScalarCylinder (f n) (t,y))
      (d.extendScalarCylinder (f (n+1)) (t,x)) x := by
  have h₀ := d.compactSmoothedJet_slice_uniform_limit n σ (f n) (hlim n) t ht
  have h₁ := d.compactSmoothedJet_slice_uniform_limit (n+1) σ (f (n+1)) (hlim (n+1)) t ht
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (h₁.mono Ioo_subset_Icc_self)
  · exact Eventually.of_forall (fun m y _ =>
      ((scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
        (scalarSmoothingRadius_pos d.hL (σ m))).iterDerivative n).average_hasDerivAt
          d.hL (d.weakLaw t) y)
  · exact fun y hy => h₀.tendsto_at (Ioo_subset_Icc_self hy)
  · exact hx

/-- A common continuous spatial jet obtained from the actual scalar
regularizations, with derivative identities on the open spatial cell at
every time including 0 and T. Identification with the weak occupation density,
periodic gluing, the time equation and strict positivity remain separate. -/
theorem exists_continuous_scalar_jet (d : SmoothPeriodicScalarInput) :
    ∃ f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      (∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop) ∧
      (∀ n, Continuous (d.extendScalarCylinder (f n))) ∧
      (∀ n t x, t∈Icc 0 d.T → x∈Ioo 0 d.L →
        HasDerivAt (fun y => d.extendScalarCylinder (f n) (t,y))
          (d.extendScalarCylinder (f (n+1)) (t,x)) x) := by
  obtain ⟨f,σ,hσ,hlim⟩ := d.compactSmoothedJets_common_uniform_limit
  exact ⟨f,σ,hσ,hlim,fun n => d.extendScalarCylinder_continuous (f n),
    fun n t x ht hx => d.uniformScalarJet_hasDerivAt_space f σ hlim n t x ht hx⟩

end SmoothPeriodicScalarInput
end
end LSV
