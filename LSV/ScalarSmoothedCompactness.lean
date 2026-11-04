import LSV.ScalarSmoothedModulus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

abbrev ScalarClosedCylinder (T L : ℝ) := (Icc (0:ℝ) T) × (Icc (0:ℝ) L)

namespace SmoothPeriodicScalarInput

/-- A bounded continuous function on the closed cylinder, obtained by
regularizing the already constructed weak law. -/
def compactSmoothedJet (d : SmoothPeriodicScalarInput) (n m : ℕ) :
    ScalarClosedCylinder d.T d.L →ᵇ ℝ := by
  let K := scalarCompactKernel d.L (scalarSmoothingRadius d.L m) d.hL
    (scalarSmoothingRadius_pos d.hL m)
  have hc : Continuous (fun z : ScalarClosedCylinder d.T d.L => ((z.1:ℝ),(z.2:ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  refine BoundedContinuousFunction.mkOfCompact
    ⟨fun z => d.smoothedDensity (K.iterDerivative n) z.1 z.2,?_⟩
  simpa only [Function.comp_def] using (d.smoothedDensity_joint_continuous (K.iterDerivative n)).comp hc

theorem compactSmoothedJet_bound (d : SmoothPeriodicScalarInput) (n m : ℕ)
    (z : ScalarClosedCylinder d.T d.L) :
    |d.compactSmoothedJet n m z|≤d.densityJetPointBudget n :=
  d.compact_smoothed_jet_point_bound n _ (scalarSmoothingRadius_pos d.hL m)
    (scalarSmoothingRadius_small d.hL m) z.1 z.2 z.1.property z.2.property

theorem compactSmoothedJet_uniformEquicontinuous (d : SmoothPeriodicScalarInput) (n : ℕ) :
    UniformEquicontinuous (fun m z => d.compactSmoothedJet n m z) := by
  let C := d.timeJetSliceBudget n
  let B := d.densityJetPointBudget (n+1)
  have hC : 0≤C := d.timeJetSliceBudget_nonnegative n
  let b := fun r : ℝ => Real.sqrt (2*r*C+2*B^2*r^2)
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hb0 : b 0=0 := by simp [b]
  apply Metric.uniformEquicontinuous_of_continuity_modulus b
    (by simpa only [hb0] using hb.tendsto 0)
  intro z w m
  have ht : |(z.1:ℝ)-(w.1:ℝ)|≤dist z w := by
    simpa only [Prod.dist_eq,Subtype.dist_eq,Real.dist_eq] using
      (le_max_left (dist z.1 w.1) (dist z.2 w.2))
  have hx : |(z.2:ℝ)-(w.2:ℝ)|≤dist z w := by
    simpa only [Prod.dist_eq,Subtype.dist_eq,Real.dist_eq] using
      (le_max_right (dist z.1 w.1) (dist z.2 w.2))
  have h := d.smoothedDensity_jet_joint_modulus
    (scalarCompactKernel d.L (scalarSmoothingRadius d.L m) d.hL (scalarSmoothingRadius_pos d.hL m))
    (scalarCompactKernel_nonnegative _ _ _ _)
    (scalarCompactKernel_mass _ _ _ _ (scalarSmoothingRadius_small d.hL m)) n
    w.1 z.1 z.2 w.2 w.1.property z.1.property z.2.property w.2.property
  have ht' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2)) hC
  have hx' := mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self (abs_nonneg _) hx) (show 0≤2*B^2 by positivity)
  have hsq : (d.compactSmoothedJet n m z-d.compactSmoothedJet n m w)^2≤
      2*dist z w*C+2*B^2*(dist z w)^2 := by
    change (d.compactSmoothedJet n m z-d.compactSmoothedJet n m w)^2≤_ at h
    dsimp [C,B] at ht' hx' ⊢
    nlinarith [h,ht',hx']
  change |d.compactSmoothedJet n m z-d.compactSmoothedJet n m w|≤b (dist z w)
  apply Real.le_sqrt_of_sq_le
  simpa only [sq_abs] using hsq

/-- Relative compactness of the actual regularized derivatives on the closed cylinder. -/
theorem compactSmoothedJet_compact_closure (d : SmoothPeriodicScalarInput) (n : ℕ) :
    IsCompact (closure (range (d.compactSmoothedJet n))) := by
  let F := d.compactSmoothedJet n
  have he := (d.compactSmoothedJet_uniformEquicontinuous n).equicontinuous
  have he' : Equicontinuous ((↑) : range F → ScalarClosedCylinder d.T d.L → ℝ) := by
    have hh := he.comp (fun f : range F => f.property.choose)
    convert hh using 1
    funext f z
    exact congrArg (fun g : ScalarClosedCylinder d.T d.L →ᵇ ℝ => g z) f.property.choose_spec.symm
  exact BoundedContinuousFunction.arzela_ascoli
    (Icc (-d.densityJetPointBudget n) (d.densityJetPointBudget n)) isCompact_Icc (range F)
    (by
      rintro f z ⟨m,rfl⟩
      exact abs_le.mp (d.compactSmoothedJet_bound n m z)) he'

/-- Uniformly convergent subsequences exist on the CLOSED cylinder for every
spatial derivative order. This does not yet identify a classical solution. -/
theorem compactSmoothedJet_exists_uniform_limit (d : SmoothPeriodicScalarInput) (n : ℕ) :
    ∃ f : ScalarClosedCylinder d.T d.L →ᵇ ℝ, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) f atTop := by
  have hc := d.compactSmoothedJet_compact_closure n
  obtain ⟨f,_,σ,hσ,hlim⟩ := hc.tendsto_subseq (fun m => subset_closure (mem_range_self m))
  refine ⟨f,σ,hσ,?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim

/-- A single increasing subsequence works for ALL spatial derivative orders.
The limits are continuous up to both time endpoints. This closes the common
uniform compactness step; their identification with the weak density and
its derivatives is still required before asserting classical regularity. -/
theorem compactSmoothedJets_common_uniform_limit (d : SmoothPeriodicScalarInput) :
    ∃ f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ ∀ n,
        TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop := by
  let S := fun n => closure (range (d.compactSmoothedJet n))
  have hc : IsCompact {f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ) | ∀ n, f n∈S n} :=
    isCompact_pi_infinite d.compactSmoothedJet_compact_closure
  let F := fun m n => d.compactSmoothedJet n m
  have hmem (m : ℕ) : F m∈{f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ) | ∀ n, f n∈S n} :=
    fun n => subset_closure (mem_range_self m)
  obtain ⟨f,_,σ,hσ,hlim⟩ := hc.tendsto_subseq hmem
  refine ⟨f,σ,hσ,fun n => ?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (tendsto_pi_nhds.mp hlim n)

end SmoothPeriodicScalarInput
end
end LSV
