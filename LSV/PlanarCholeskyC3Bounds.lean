import LSV.ScalarC3Budget
import LSV.ScalarCompactC3Composition
import LSV.PlanarEllipticCholesky

open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LSV
noncomputable section

/-- Ellipticity and an order-zero budget place the two actual Cholesky
pivots in the same fixed compact positive interval. -/
theorem planarCholesky_pivots_mem_Icc (A C E ε K : ℝ)
    (hε : 0 < ε) (hA : ‖A‖ ≤ K) (hE : ‖E‖ ≤ K)
    (hell : ∀u v : ℝ, ε*(u^2+v^2) ≤ A*u^2+2*C*u*v+E*v^2) :
    A ∈ Icc ε K ∧ E-C^2/A ∈ Icc ε K := by
  obtain ⟨ha,hs⟩ := planar_elliptic_pivots A C E ε hε hell
  have ha0 : 0 < A := hε.trans_le ha
  have hau : A ≤ K := (le_abs_self A).trans (by simpa [Real.norm_eq_abs] using hA)
  have heu : E ≤ K := (le_abs_self E).trans (by simpa [Real.norm_eq_abs] using hE)
  refine ⟨⟨ha,hau⟩,⟨hs,?_⟩⟩
  exact (sub_le_self E (div_nonneg (sq_nonneg C) ha0.le)).trans heu

/-- A uniform bound for the actual Cholesky functions and all their
Fréchet derivatives through order three. The constant is chosen before
the three fields, and depends only on the ellipticity and input budget.
No derivatives of time-dependent coefficients occur in this statement. -/
theorem planarCholesky_uniform_C3_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ε K : ℝ) (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃L : ℝ, 0 ≤ L ∧ ∀(A C E : X → ℝ),
      ContDiff ℝ 3 A → ContDiff ℝ 3 C → ContDiff ℝ 3 E →
      (∀m : ℕ, m ≤ 3 → ∀x, ‖iteratedFDeriv ℝ m A x‖ ≤ K) →
      (∀m : ℕ, m ≤ 3 → ∀x, ‖iteratedFDeriv ℝ m C x‖ ≤ K) →
      (∀m : ℕ, m ≤ 3 → ∀x, ‖iteratedFDeriv ℝ m E x‖ ≤ K) →
      (∀x u v, ε*(u^2+v^2) ≤ A x*u^2+2*C x*u*v+E x*v^2) →
      ∀i : Fin 3,
        ContDiff ℝ 3 (fun x => planarCholesky (A x) (C x) (E x) i) ∧
        ∀m : ℕ, m ≤ 3 → ∀x,
          ‖iteratedFDeriv ℝ m (fun y => planarCholesky (A y) (C y) (E y) i) x‖ ≤ L := by
  have hSU : Icc ε K ⊆ Ioi (0:ℝ) := fun _ hx => hε.trans_le hx.1
  have hi : ContDiffOn ℝ 3 (fun z : ℝ => z⁻¹) (Ioi 0) :=
    contDiffOn_id.inv (fun _ hx => ne_of_gt hx)
  have hs : ContDiffOn ℝ 3 Real.sqrt (Ioi 0) :=
    contDiffOn_id.sqrt (fun _ hx => ne_of_gt hx)
  have his : ContDiffOn ℝ 3 (fun z : ℝ => (Real.sqrt z)⁻¹) (Ioi 0) :=
    hs.inv (fun _ hx => (Real.sqrt_pos.mpr hx).ne')
  obtain ⟨Bi,hBi,hbi⟩ := scalar_compact_C3_composition_bound (E:=X)
    (fun z : ℝ => z⁻¹) (Ioi 0) (Icc ε K) isOpen_Ioi isCompact_Icc hSU hi
  obtain ⟨Bs,hBs,hbs⟩ := scalar_compact_C3_composition_bound (E:=X)
    Real.sqrt (Ioi 0) (Icc ε K) isOpen_Ioi isCompact_Icc hSU hs
  obtain ⟨Bis,hBis,hbis⟩ := scalar_compact_C3_composition_bound (E:=X)
    (fun z : ℝ => (Real.sqrt z)⁻¹) (Ioi 0) (Icc ε K) isOpen_Ioi isCompact_Icc hSU his
  let Ki := Bi*(K+1)^3
  let Ks := Bs*(K+1)^3
  let Kis := Bis*(K+1)^3
  let Ke := K + 8*(8*K*K)*Ki
  let L := Ks + 8*K*Kis + Bs*(Ke+1)^3
  have hKi : 0 ≤ Ki := by dsimp [Ki]; positivity
  have hKs : 0 ≤ Ks := by dsimp [Ks]; positivity
  have hKis : 0 ≤ Kis := by dsimp [Kis]; positivity
  have hKe : 0 ≤ Ke := by dsimp [Ke]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hmid : 0 ≤ 8*K*Kis := by positivity
  have hlast : 0 ≤ Bs*(Ke+1)^3 := by positivity
  have hLfirst : Ks ≤ L := by dsimp [L]; linarith
  have hLmid : 8*K*Kis ≤ L := by dsimp [L]; linarith
  have hLlast : Bs*(Ke+1)^3 ≤ L := by dsimp [L]; linarith
  refine ⟨L,hL,?_⟩
  intro A C E hA hC hE hAb hCb hEb hell
  have hp (x : X) := planarCholesky_pivots_mem_Icc (A x) (C x) (E x) ε K hε
    (by simpa only [norm_iteratedFDeriv_zero] using hAb 0 (by omega) x)
    (by simpa only [norm_iteratedFDeriv_zero] using hEb 0 (by omega) x) (hell x)
  have hAr : Set.range A ⊆ Icc ε K := by rintro _ ⟨x,rfl⟩; exact (hp x).1
  obtain ⟨hAi,hAib⟩ := hbi A hA hAr K hK hAb
  obtain ⟨hAs,hAsb⟩ := hbs A hA hAr K hK hAb
  obtain ⟨hAis,hAisb⟩ := hbis A hA hAr K hK hAb
  have hC2 : ContDiff ℝ 3 (fun x => C x*C x) := hC.mul hC
  have hC2b := scalar_C3_mul_budget C C hC hC K K hK hK hCb hCb
  have hPi : ContDiff ℝ 3 (fun x => (C x*C x)*(A x)⁻¹) := hC2.mul hAi
  have hPib := scalar_C3_mul_budget (fun x => C x*C x) (fun x => (A x)⁻¹)
    hC2 hAi (8*K*K) Ki (by positivity) hKi hC2b hAib
  let S : X → ℝ := fun x => E x - (C x*C x)*(A x)⁻¹
  have hSc : ContDiff ℝ 3 S := hE.sub hPi
  have hSb : ∀m : ℕ, m ≤ 3 → ∀x, ‖iteratedFDeriv ℝ m S x‖ ≤ Ke :=
    scalar_C3_sub_budget E (fun x => (C x*C x)*(A x)⁻¹) hE hPi
      K (8*(8*K*K)*Ki) hEb hPib
  have hSr : Set.range S ⊆ Icc ε K := by
    rintro _ ⟨x,rfl⟩
    simpa only [S, pow_two, div_eq_mul_inv] using (hp x).2
  obtain ⟨hSs,hSsb⟩ := hbs S hSc hSr Ke hKe hSb
  have hCs : ContDiff ℝ 3 (fun x => C x*(Real.sqrt (A x))⁻¹) := hC.mul hAis
  have hCsb := scalar_C3_mul_budget C (fun x => (Real.sqrt (A x))⁻¹)
    hC hAis K Kis hK hKis hCb hAisb
  intro i
  fin_cases i
  · refine ⟨hAs,?_⟩
    intro m hm x
    exact (hAsb m hm x).trans hLfirst
  · refine ⟨?_,?_⟩
    · change ContDiff ℝ 3 (fun x => C x / Real.sqrt (A x))
      simpa only [div_eq_mul_inv] using hCs
    · intro m hm x
      have hh := hCsb m hm x
      simp only [← div_eq_mul_inv] at hh
      exact hh.trans hLmid
  · refine ⟨?_,?_⟩
    · change ContDiff ℝ 3 (fun x => Real.sqrt (E x - (C x)^2 / A x))
      simpa only [Function.comp_def, S, pow_two, div_eq_mul_inv] using hSs
    · intro m hm x
      have hh := hSsb m hm x
      simp only [Function.comp_def, S, ← pow_two, ← div_eq_mul_inv] at hh
      exact hh.trans hLlast

end
end LSV
