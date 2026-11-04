import LSV.RealFourierFiniteStep

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
variable {ι : Type*} [Fintype ι]

def h4Pairing (Lx Ly : ℝ) (f g : ℝ × ℝ → ℝ) : ℝ :=
  ∑ γ ∈ h4Indices, rectIntegral Lx Ly (fun x y => mixedPartial γ f (x,y)*mixedPartial γ g (x,y))

theorem rectFunctional_product_sums (Lx Ly : ℝ) (F G : ι → C(ℝ × ℝ,ℝ)) (b c : ι → ℝ) :
    rectFunctional Lx Ly ((∑ i, b i • F i)*(∑ j, c j • G j)) =
      ∑ i, b i*(∑ j, rectFunctional Lx Ly (F i*G j)*c j) := by
  simp only [Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem h4Pairing_finiteEntropyPotentials (Lx Ly : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (b c : ι → ℝ) :
    h4Pairing Lx Ly (finiteEntropyPotential B b) (finiteEntropyPotential B c) =
      ∑ i, b i*(∑ j, h4Gram Lx Ly B i j*c j) := by
  have hγ (γ : ℕ × ℕ) : rectIntegral Lx Ly (fun x y =>
      mixedPartial γ (finiteEntropyPotential B b) (x,y)*mixedPartial γ (finiteEntropyPotential B c) (x,y)) =
      ∑ i, b i*(∑ j, (rectIntegral Lx Ly (fun x y => mixedPartial γ (B i) (x,y)*mixedPartial γ (B j) (x,y)))*c j) := by
    let F (i : ι) : C(ℝ × ℝ,ℝ) := ⟨mixedPartial γ (B i),(mixedPartial_smooth γ _ (hB i)).continuous⟩
    have hs (a : ι → ℝ) : (∑ i, a i • F i) =
        (⟨mixedPartial γ (finiteEntropyPotential B a),(mixedPartial_smooth γ _ (finiteEntropyPotential_smooth B hB a)).continuous⟩ : C(ℝ × ℝ,ℝ)) := by
      ext w
      change (∑ i, a i • F i) w = mixedPartial γ (finiteEntropyPotential B a) w
      rw [mixedPartial_finiteEntropyPotential γ B hB a]
      simp [F,finiteEntropyPotential]
    have hg := rectFunctional_product_sums Lx Ly F F b c
    rw [hs b,hs c] at hg
    exact hg
  unfold h4Pairing
  simp_rw [hγ]
  unfold h4Gram
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

namespace PeriodicLSVCoefficients

theorem finiteWeakResidual_test_combination (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (pOld : ℝ × ℝ → ℝ) (τ : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hBper : ∀ i, PeriodicXY (B i) d.Lx d.Ly)
    (hpOld : Continuous pOld) (c b : ι → ℝ) :
    (∑ i, b i*d.finiteWeakResidual q pOld τ B c i) = rectIntegral d.Lx d.Ly (fun x y =>
      (d.densityData q (finiteEntropyPotential B c) hq hpq hpqper
        (finiteEntropyPotential_smooth B hB c) (finiteEntropyPotential_periodic d.Lx d.Ly B hBper c)).stepResidual
          pOld τ (x,y)*finiteEntropyPotential B b (x,y)) := by
  let e := d.densityData q (finiteEntropyPotential B c) hq hpq hpqper
    (finiteEntropyPotential_smooth B hB c) (finiteEntropyPotential_periodic d.Lx d.Ly B hBper c)
  let I := rectFunctional d.Lx d.Ly
  let f (i : ι) : C(ℝ × ℝ,ℝ) := ⟨fun w => e.stepResidual pOld τ w*B i w,
    (e.stepResidual_continuous pOld hpOld τ).mul (hB i).continuous⟩
  have hsum : I (∑ i, b i • f i)=∑ i, b i*I (f i) := by simp
  have hi (i : ι) : d.finiteWeakResidual q pOld τ B c i=I (f i) :=
    d.finiteWeakResidual_eq_actual q pOld τ B hq hpq hpqper hB hBper hpOld c i
  simp_rw [hi]
  rw [← hsum]
  change rectIntegral d.Lx d.Ly (fun x y => (∑ i, b i • f i) (x,y)) = _
  congr 1
  funext x y
  simp [f,e,finiteEntropyPotential,Finset.mul_sum,mul_assoc,mul_left_comm]

/-- A zero of the constructed vector system satisfies the actual H4 weak
equation against EVERY test in the chosen finite span. The penalty is its
integrated derivative pairing, not a formal coordinate quadratic form. -/
theorem finite_periodic_step_weak_equation (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (pOld : ℝ × ℝ → ℝ) (τ κ : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hBper : ∀ i, PeriodicXY (B i) d.Lx d.Ly)
    (hpOld : Continuous pOld) (c : ι → ℝ)
    (hzero : d.penalizedFiniteResidual q pOld τ κ B c=0) (b : ι → ℝ) :
    let e := d.densityData q (finiteEntropyPotential B c) hq hpq hpqper
      (finiteEntropyPotential_smooth B hB c) (finiteEntropyPotential_periodic d.Lx d.Ly B hBper c);
    κ*h4Pairing d.Lx d.Ly (finiteEntropyPotential B b) (finiteEntropyPotential B c)+
      rectIntegral d.Lx d.Ly (fun x y => e.stepResidual pOld τ (x,y)*finiteEntropyPotential B b (x,y))=0 := by
  have hs : (∑ i, b i*d.penalizedFiniteResidual q pOld τ κ B c i)=0 := by
    simp only [hzero,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  have hpen : (∑ i, b i*finiteH4Penalty d.Lx d.Ly κ B c i) =
      κ*h4Pairing d.Lx d.Ly (finiteEntropyPotential B b) (finiteEntropyPotential B c) := by
    rw [h4Pairing_finiteEntropyPotentials d.Lx d.Ly B hB b c]
    unfold finiteH4Penalty
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [penalizedFiniteResidual,mul_add,Finset.sum_add_distrib] at hs
  rw [hpen,d.finiteWeakResidual_test_combination q pOld τ B hq hpq hpqper hB hBper hpOld c b] at hs
  exact hs
end PeriodicLSVCoefficients
end
end LSV
