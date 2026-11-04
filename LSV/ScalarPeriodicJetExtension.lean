import LSV.ScalarContinuousInitialTrace

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalar_periodic_representative (L : ℝ) (hL : 0<L)
    (F : ℝ → ℝ) (hp : Function.Periodic F L) (x : ℝ) :
    F (scalarCellRepresentative L ((x/L : ℝ) : UnitAddCircle))=F x :=
  (scalarCircleField_rep L (fun tx => F tx.2) (fun _ => hp)
    (0,((x/L : ℝ) : UnitAddCircle))).symm.trans
      (scalarCircleField_coe L hL (fun tx => F tx.2) (fun _ => hp) 0 x)

theorem scalarCellRepresentative_mem (L : ℝ) (hL : 0<L) (z : UnitAddCircle) :
    scalarCellRepresentative L z∈Icc 0 L := by
  have h := (AddCircle.equivIco (1:ℝ) 0 z).property
  constructor
  · exact mul_nonneg hL.le h.1
  · change L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)≤L
    have hh : (AddCircle.equivIco (1:ℝ) 0 z : ℝ)≤1 := by simpa using h.2.le
    nlinarith

namespace SmoothPeriodicScalarInput

/-- Periodic extension in space and continuous clamping in time. Smoothness
across the spatial seam will be PROVED by uniform convergence of all jets.
No smooth time extension outside the cylinder is claimed. -/
def periodicScalarExtension (d : SmoothPeriodicScalarInput)
    (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ) (tx : ℝ × ℝ) : ℝ :=
  f (projIcc 0 d.T d.hT.le tx.1,
    ⟨scalarCellRepresentative d.L ((tx.2/d.L : ℝ) : UnitAddCircle),
      scalarCellRepresentative_mem d.L d.hL _⟩)

theorem periodicScalarExtension_periodic (d : SmoothPeriodicScalarInput)
    (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ) (t : ℝ) :
    Function.Periodic (fun x => d.periodicScalarExtension f (t,x)) d.L := by
  intro x
  unfold periodicScalarExtension
  have he : (((x+d.L)/d.L : ℝ) : UnitAddCircle)=((x/d.L : ℝ) : UnitAddCircle) := by
    rw [add_div,div_self d.hL.ne']; simp
  simp only [he]

/-- Uniform convergence on the whole spatial line follows from periodicity,
without any continuity assumption on the chosen circle representative. -/
theorem periodicScalarExtension_uniform_limit (d : SmoothPeriodicScalarInput)
    (n : ℕ) (σ : ℕ → ℕ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) f atTop) :
    TendstoUniformly (fun m (tx : ℝ × ℝ) => d.smoothedDensity
      ((scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
        (scalarSmoothingRadius_pos d.hL (σ m))).iterDerivative n)
      (projIcc 0 d.T d.hT.le tx.1) tx.2) (d.periodicScalarExtension f) atTop := by
  let R : ℝ × ℝ → ScalarClosedCylinder d.T d.L := fun tx =>
    (projIcc 0 d.T d.hT.le tx.1,
      ⟨scalarCellRepresentative d.L ((tx.2/d.L : ℝ) : UnitAddCircle),
        scalarCellRepresentative_mem d.L d.hL _⟩)
  have hh := hlim.comp R
  convert hh using 1
  · funext m tx
    exact (scalar_periodic_representative d.L d.hL _
      (((scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
        (scalarSmoothingRadius_pos d.hL (σ m))).iterDerivative n).average_periodic
          (d.weakLaw (projIcc 0 d.T d.hT.le tx.1))) tx.2).symm
  · rfl

theorem periodicScalarExtension_continuous (d : SmoothPeriodicScalarInput)
    (n : ℕ) (σ : ℕ → ℕ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) f atTop) :
    Continuous (d.periodicScalarExtension f) := by
  apply (d.periodicScalarExtension_uniform_limit n σ f hlim).continuous
  refine (Eventually.of_forall (fun m => ?_)).frequently
  have hp : Continuous (fun tx : ℝ × ℝ => ((projIcc 0 d.T d.hT.le tx.1 : ℝ),tx.2)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hc := (d.smoothedDensity_joint_continuous
    ((scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
      (scalarSmoothingRadius_pos d.hL (σ m))).iterDerivative n)).comp hp
  simpa only [Function.comp_def] using hc

theorem periodicScalarExtension_eq_cell (d : SmoothPeriodicScalarInput)
    (n : ℕ) (σ : ℕ → ℕ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) f atTop)
    (t x : ℝ) (ht : t∈Icc 0 d.T) (hx : x∈Icc 0 d.L) :
    d.periodicScalarExtension f (t,x)=d.extendScalarCylinder f (t,x) := by
  have h₁ := (d.periodicScalarExtension_uniform_limit n σ f hlim).tendsto_at (t,x)
  have h₂ := hlim.tendsto_at (⟨t,ht⟩,⟨x,hx⟩)
  simp only [projIcc_of_mem _ ht] at h₁
  rw [d.extendScalarCylinder_eq f t x ht hx]
  exact tendsto_nhds_unique h₁ h₂

/-- Genuine spatial derivatives at ALL real points, including every periodic
seam. Uniform convergence of the derivative sequence proves the gluing. -/
theorem periodicScalarExtension_hasDerivAt (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => d.periodicScalarExtension (f n) (t,y))
      (d.periodicScalarExtension (f (n+1)) (t,x)) x := by
  have h₀ := (d.periodicScalarExtension_uniform_limit n σ (f n) (hlim n)).comp (fun y : ℝ => (t,y))
  have h₁ := (d.periodicScalarExtension_uniform_limit (n+1) σ (f (n+1)) (hlim (n+1))).comp (fun y : ℝ => (t,y))
  apply hasDerivAt_of_tendstoUniformly h₁
  · exact Eventually.of_forall (fun m y =>
      ((scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
        (scalarSmoothingRadius_pos d.hL (σ m))).iterDerivative n).average_hasDerivAt
          d.hL (d.weakLaw (projIcc 0 d.T d.hT.le t)) y)
  · exact fun y => h₀.tendsto_at y

theorem periodicScalarExtension_smooth_space (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (n : ℕ) (t : ℝ) : ContDiff ℝ ∞ (fun x => d.periodicScalarExtension (f n) (t,x)) := by
  have hall (k : ℕ) : ∀ n, ContDiff ℝ k (fun x => d.periodicScalarExtension (f n) (t,x)) := by
    induction k with
    | zero =>
      intro n
      exact contDiff_zero.mpr ((d.periodicScalarExtension_continuous n σ (f n) (hlim n)).comp
        (continuous_const.prodMk continuous_id))
    | succ k ih =>
      intro n
      rw [show ((k+1:ℕ):ℕ∞ω)=(k:ℕ∞ω)+1 by simp,contDiff_succ_iff_deriv]
      refine ⟨fun x => (d.periodicScalarExtension_hasDerivAt f σ hlim n t x).differentiableAt,by simp,?_⟩
      rw [show deriv (fun x => d.periodicScalarExtension (f n) (t,x))=
        (fun x => d.periodicScalarExtension (f (n+1)) (t,x)) from
          funext (fun x => (d.periodicScalarExtension_hasDerivAt f σ hlim n t x).deriv)]
      exact ih (n+1)
  exact contDiff_infty.mpr (fun k => hall k n)

end SmoothPeriodicScalarInput
end
end LSV
