import LSV.PenalizedFiniteResidual
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set Metric
open scoped ContDiff Topology
namespace LSV
noncomputable section

/-- Rectangular integration and the actual restricted planar measure agree. -/
theorem rectIntegral_eq_setIntegral (Lx Ly : ℝ) (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    rectIntegral Lx Ly (fun x y => F (x,y)) = ∫ w in fundamentalRectangle Lx Ly, F w := by
  have hi := integral_prod F (continuous_rect_integrable Lx Ly (fun x y => F (x,y)) hF)
  rw [Measure.prod_restrict,← Measure.volume_eq_prod ℝ ℝ] at hi
  exact hi.symm

theorem h4Energy_controls_square (Lx Ly : ℝ) (f : ℝ × ℝ → ℝ) :
    rectIntegral Lx Ly (fun x y => (f (x,y))^2) ≤ h4Energy Lx Ly f := by
  have hz : (0,0) ∈ h4Indices := by decide
  have hb := Finset.single_le_sum (s := h4Indices)
    (f := fun γ => rectIntegral Lx Ly (fun x y => (mixedPartial γ f (x,y))^2))
    (fun γ _ => integral_nonneg (fun x => integral_nonneg (fun y => sq_nonneg _))) hz
  exact hb

/-- Vanishing H4 energy forces the smooth potential itself to vanish on
its fundamental rectangle. Continuity removes the a.e. exceptional set. -/
theorem h4Energy_zero_implies_eqOn_zero (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hzero : h4Energy Lx Ly f=0) :
    EqOn f (fun _ => 0) (fundamentalRectangle Lx Ly) := by
  have hs := h4Energy_controls_square Lx Ly f
  have hI : rectIntegral Lx Ly (fun x y => (f (x,y))^2)=0 := by
    rw [hzero] at hs
    exact le_antisymm hs (integral_nonneg (fun x => integral_nonneg (fun y => sq_nonneg _)))
  rw [rectIntegral_eq_setIntegral Lx Ly (fun w => (f w)^2) (hf.continuous.pow 2)] at hI
  have hi : Integrable (fun w => (f w)^2) (volume.restrict (fundamentalRectangle Lx Ly)) :=
    (hf.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun w => sq_nonneg (f w))) hi).mp hI
  have hfe : f =ᵐ[volume.restrict (fundamentalRectangle Lx Ly)] (fun _ => 0) :=
    hae.mono (fun w hw => sq_eq_zero_iff.mp hw)
  apply Measure.eqOn_of_ae_eq hfe hf.continuous.continuousOn continuousOn_const
  unfold fundamentalRectangle
  rw [interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
    closure_Ioo (ne_of_lt hLx),closure_Ioo (ne_of_lt hLy)]

variable {ι : Type*} [Fintype ι]

/-- Independence is a property of the CHOSEN finite discretization family,
not an additional hypothesis on the LSV coefficients. It must be verified
when the Fourier family is instantiated. -/
def FiniteBasisIndependentOnRectangle (Lx Ly : ℝ) (B : ι → ℝ × ℝ → ℝ) : Prop :=
  ∀ c : ι → ℝ, EqOn (finiteEntropyPotential B c) (fun _ => 0) (fundamentalRectangle Lx Ly) → c=0

theorem h4Energy_positive_of_independent (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (B : ι → ℝ × ℝ → ℝ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hind : FiniteBasisIndependentOnRectangle Lx Ly B) (c : ι → ℝ) (hc : c ≠ 0) :
    0 < h4Energy Lx Ly (finiteEntropyPotential B c) := by
  apply lt_of_le_of_ne (h4Energy_nonnegative _ _ _)
  intro hz
  apply hc
  exact hind c (h4Energy_zero_implies_eqOn_zero Lx Ly hLx hLy _
    (finiteEntropyPotential_smooth B hB c) hz.symm)

theorem h4Energy_coefficients_continuous (Lx Ly : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) :
    Continuous (fun c => h4Energy Lx Ly (finiteEntropyPotential B c)) := by
  have hc : Continuous (fun c : ι → ℝ => ∑ i, c i*(∑ j, h4Gram Lx Ly B i j*c j)) := by
    apply continuous_finsetSum
    intro i _
    apply (continuous_apply i).mul
    apply continuous_finsetSum
    intro j _
    exact (continuous_apply j).const_mul _
  convert hc using 1
  funext c
  exact h4Energy_finiteEntropyPotential Lx Ly B hB c

theorem h4Energy_coefficients_homogeneous (Lx Ly : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (r : ℝ) (c : ι → ℝ) :
    h4Energy Lx Ly (finiteEntropyPotential B (r • c)) = r^2*h4Energy Lx Ly (finiteEntropyPotential B c) := by
  rw [h4Energy_finiteEntropyPotential Lx Ly B hB (r • c),h4Energy_finiteEntropyPotential Lx Ly B hB c]
  simp only [Pi.smul_apply,smul_eq_mul]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (∑ j, h4Gram Lx Ly B i j*(r*c j))=r*(∑ j, h4Gram Lx Ly B i j*c j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hi]
  ring

/-- Coercivity is derived from the actual derivative energy and compactness
of the coefficient unit sphere. No norm-equivalence constant is assumed. -/
theorem h4Energy_coercive_of_independent (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (B : ι → ℝ × ℝ → ℝ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hind : FiniteBasisIndependentOnRectangle Lx Ly B) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ c : ι → ℝ, lam*‖c‖^2 ≤ h4Energy Lx Ly (finiteEntropyPotential B c) := by
  let E := fun c : ι → ℝ => h4Energy Lx Ly (finiteEntropyPotential B c)
  have hEc : Continuous E := h4Energy_coefficients_continuous Lx Ly B hB
  have hnorm (c : ι → ℝ) (hc : c ≠ 0) : (‖c‖⁻¹ • c) ∈ sphere (0 : ι → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hc)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
  by_cases hs : (sphere (0 : ι → ℝ) 1).Nonempty
  · obtain ⟨u,hu,hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hs hEc.continuousOn
    have hun : u ≠ 0 := by
      intro h0
      simpa [h0] using hu
    have hEu : 0 < E u := h4Energy_positive_of_independent Lx Ly hLx hLy B hB hind u hun
    refine ⟨E u,hEu,?_⟩
    intro c
    by_cases hc : c=0
    · simp only [hc,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact h4Energy_nonnegative _ _ _
    · have hmc := hmin (hnorm c hc)
      have hm := mul_le_mul_of_nonneg_right hmc (sq_nonneg ‖c‖)
      have hhom := h4Energy_coefficients_homogeneous Lx Ly B hB (‖c‖⁻¹) c
      change E (‖c‖⁻¹ • c)=(‖c‖⁻¹)^2*E c at hhom
      have he : E (‖c‖⁻¹ • c)*‖c‖^2=E c := by
        rw [hhom]
        field_simp [norm_ne_zero_iff.mpr hc]
      rw [he] at hm
      exact hm
  · refine ⟨1,by norm_num,?_⟩
    intro c
    have hc : c=0 := by
      by_contra hcn
      exact hs ⟨_,hnorm c hcn⟩
    simp only [hc,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact h4Energy_nonnegative _ _ _
end
end LSV
