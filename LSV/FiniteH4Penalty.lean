import LSV.UniformPeriodicSources

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

def repeatedPartialX : ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, f => f
  | n+1, f => partialX (repeatedPartialX n f)
def repeatedPartialY : ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, f => f
  | n+1, f => partialY (repeatedPartialY n f)
def mixedPartial (γ : ℕ × ℕ) (f : ℝ × ℝ → ℝ) :=
  repeatedPartialX γ.1 (repeatedPartialY γ.2 f)
def h4Indices : Finset (ℕ × ℕ) :=
  (Finset.range 5 ×ˢ Finset.range 5).filter (fun γ => γ.1+γ.2 ≤ 4)

theorem repeatedPartialX_smooth (n : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (repeatedPartialX n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact smooth_partialX _ ih

theorem repeatedPartialY_smooth (n : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (repeatedPartialY n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact smooth_partialY _ ih

theorem mixedPartial_smooth (γ : ℕ × ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (mixedPartial γ f) :=
  repeatedPartialX_smooth _ _ (repeatedPartialY_smooth _ _ hf)

variable {ι : Type*} [Fintype ι]

theorem partialX_finiteEntropyPotential (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (c : ι → ℝ) :
    partialX (finiteEntropyPotential B c)=finiteEntropyPotential (fun i => partialX (B i)) c := by
  funext w
  rcases w with ⟨x,y⟩
  have hd := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => (smooth_slice_derivative_x _ (hB i) x y).const_mul (c i))
  have he : (∑ i, fun s => c i*B i (s,y)) = (fun s => finiteEntropyPotential B c (s,y)) := by
    funext s
    simp [finiteEntropyPotential]
  rw [he] at hd
  exact (smooth_slice_derivative_x _ (finiteEntropyPotential_smooth B hB c) x y).unique hd

theorem partialY_finiteEntropyPotential (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (c : ι → ℝ) :
    partialY (finiteEntropyPotential B c)=finiteEntropyPotential (fun i => partialY (B i)) c := by
  funext w
  rcases w with ⟨x,y⟩
  have hd := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => (smooth_slice_derivative_y _ (hB i) x y).const_mul (c i))
  have he : (∑ i, fun s => c i*B i (x,s)) = (fun s => finiteEntropyPotential B c (x,s)) := by
    funext s
    simp [finiteEntropyPotential]
  rw [he] at hd
  exact (smooth_slice_derivative_y _ (finiteEntropyPotential_smooth B hB c) x y).unique hd

theorem repeatedPartialX_finiteEntropyPotential (n : ℕ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (c : ι → ℝ) :
    repeatedPartialX n (finiteEntropyPotential B c)=finiteEntropyPotential (fun i => repeatedPartialX n (B i)) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialX (repeatedPartialX n (finiteEntropyPotential B c))=finiteEntropyPotential (fun i => partialX (repeatedPartialX n (B i))) c
    rw [ih,partialX_finiteEntropyPotential _ (fun i => repeatedPartialX_smooth n _ (hB i))]

theorem repeatedPartialY_finiteEntropyPotential (n : ℕ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (c : ι → ℝ) :
    repeatedPartialY n (finiteEntropyPotential B c)=finiteEntropyPotential (fun i => repeatedPartialY n (B i)) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialY (repeatedPartialY n (finiteEntropyPotential B c))=finiteEntropyPotential (fun i => partialY (repeatedPartialY n (B i))) c
    rw [ih,partialY_finiteEntropyPotential _ (fun i => repeatedPartialY_smooth n _ (hB i))]

theorem mixedPartial_finiteEntropyPotential (γ : ℕ × ℕ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (c : ι → ℝ) :
    mixedPartial γ (finiteEntropyPotential B c)=finiteEntropyPotential (fun i => mixedPartial γ (B i)) c := by
  unfold mixedPartial
  rw [repeatedPartialY_finiteEntropyPotential γ.2 B hB c,
    repeatedPartialX_finiteEntropyPotential γ.1 _ (fun i => repeatedPartialY_smooth γ.2 _ (hB i)) c]

/-- The Gram identity is proved for genuine rectangular integrals. -/
theorem rectFunctional_square_sum (Lx Ly : ℝ) (F : ι → C(ℝ × ℝ,ℝ)) (c : ι → ℝ) :
    rectFunctional Lx Ly ((∑ i, c i • F i)^2) =
      ∑ i, c i*(∑ j, rectFunctional Lx Ly (F i*F j)*c j) := by
  rw [pow_two]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (F j) (F i)]
  ring

def h4Energy (Lx Ly : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∑ γ ∈ h4Indices, rectIntegral Lx Ly (fun x y => (mixedPartial γ f (x,y))^2)
def h4Gram (Lx Ly : ℝ) (B : ι → ℝ × ℝ → ℝ) (i j : ι) : ℝ :=
  ∑ γ ∈ h4Indices, rectIntegral Lx Ly (fun x y => mixedPartial γ (B i) (x,y)*mixedPartial γ (B j) (x,y))
def finiteH4Penalty (Lx Ly κ : ℝ) (B : ι → ℝ × ℝ → ℝ) (c : ι → ℝ) (i : ι) : ℝ :=
  κ*∑ j, h4Gram Lx Ly B i j*c j

theorem h4Energy_nonnegative (Lx Ly : ℝ) (f : ℝ × ℝ → ℝ) :
    0 ≤ h4Energy Lx Ly f := by
  apply Finset.sum_nonneg
  intro γ _
  apply integral_nonneg
  intro x
  exact integral_nonneg (fun y => sq_nonneg _)

theorem h4Gram_symmetric (Lx Ly : ℝ) (B : ι → ℝ × ℝ → ℝ) (i j : ι) :
    h4Gram Lx Ly B i j=h4Gram Lx Ly B j i := by
  simp only [h4Gram,mul_comm]

theorem h4Energy_finiteEntropyPotential (Lx Ly : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (c : ι → ℝ) :
    h4Energy Lx Ly (finiteEntropyPotential B c) = ∑ i, c i*(∑ j, h4Gram Lx Ly B i j*c j) := by
  have hγ (γ : ℕ × ℕ) : rectIntegral Lx Ly (fun x y => (mixedPartial γ (finiteEntropyPotential B c) (x,y))^2) =
      ∑ i, c i*(∑ j, (rectIntegral Lx Ly (fun x y => mixedPartial γ (B i) (x,y)*mixedPartial γ (B j) (x,y)))*c j) := by
    let F (i : ι) : C(ℝ × ℝ,ℝ) := ⟨mixedPartial γ (B i),(mixedPartial_smooth γ _ (hB i)).continuous⟩
    have hs : (∑ i, c i • F i) =
        (⟨mixedPartial γ (finiteEntropyPotential B c),(mixedPartial_smooth γ _ (finiteEntropyPotential_smooth B hB c)).continuous⟩ : C(ℝ × ℝ,ℝ)) := by
      ext w
      change (∑ i, c i • F i) w = mixedPartial γ (finiteEntropyPotential B c) w
      rw [mixedPartial_finiteEntropyPotential γ B hB c]
      simp [F,finiteEntropyPotential]
    have hg := rectFunctional_square_sum Lx Ly F c
    rw [hs] at hg
    exact hg
  unfold h4Energy
  simp_rw [hγ]
  unfold h4Gram
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem finiteH4Penalty_continuous (Lx Ly κ : ℝ) (B : ι → ℝ × ℝ → ℝ) :
    Continuous (finiteH4Penalty Lx Ly κ B) := by
  apply continuous_pi
  intro i
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro j _
  exact (continuous_apply j).const_mul _

/-- The radial penalty is EXACTLY kappa times the H4 derivative energy,
not a substitute Euclidean coefficient penalty. -/
theorem finiteH4Penalty_radial (Lx Ly κ : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (c : ι → ℝ) :
    (∑ i, c i*finiteH4Penalty Lx Ly κ B c i)=κ*h4Energy Lx Ly (finiteEntropyPotential B c) := by
  rw [h4Energy_finiteEntropyPotential Lx Ly B hB c]
  unfold finiteH4Penalty
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end
end LSV
