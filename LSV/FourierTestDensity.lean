import LSV.FourierPolynomialTimeControl
import Mathlib.Analysis.Fourier.AddCircleMulti

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false

namespace LSV
noncomputable section

/-- Normalisation concerns only the torus coordinates. No Haar integral is
substituted for the unnormalised Lebesgue integrals of the finite scheme. -/
def normalizedTorusPoint (Lx Ly : ℝ) (z : ℝ × ℝ) : UnitAddTorus (Fin 2) :=
  ![((z.1/Lx : ℝ) : UnitAddCircle),((z.2/Ly : ℝ) : UnitAddCircle)]

theorem mFourier_normalizedTorusPoint (Lx Ly : ℝ) (n : Fin 2 → ℤ) (z : ℝ × ℝ) :
    UnitAddTorus.mFourier n (normalizedTorusPoint Lx Ly z)=
      Complex.exp ((realFourierPhase Lx Ly (n 0) (n 1) z : ℝ)*Complex.I) := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,
    normalizedTorusPoint,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
  congr 1
  simp only [realFourierPhase,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_div,
    Complex.ofReal_intCast,Complex.ofReal_ofNat,Complex.ofReal_one,div_one]
  ring

theorem mFourier_normalized_real (Lx Ly : ℝ) (n : Fin 2 → ℤ) (z : ℝ × ℝ) :
    (UnitAddTorus.mFourier n (normalizedTorusPoint Lx Ly z)).re=
      realFourierMode Lx Ly (n 0) (n 1) false z := by
  rw [mFourier_normalizedTorusPoint,Complex.exp_ofReal_mul_I_re]
  rfl

theorem mFourier_normalized_imag (Lx Ly : ℝ) (n : Fin 2 → ℤ) (z : ℝ × ℝ) :
    (UnitAddTorus.mFourier n (normalizedTorusPoint Lx Ly z)).im=
      realFourierMode Lx Ly (n 0) (n 1) true z := by
  rw [mFourier_normalizedTorusPoint,Complex.exp_ofReal_mul_I_im]
  rfl

/-- A finite actual complex Fourier polynomial approximates each continuous
real torus test uniformly. Its existence is proved from Mathlib's audited
Stone-Weierstrass theorem, not added as an approximation premise. -/
theorem torus_test_complex_polynomial_dense (f : C(UnitAddTorus (Fin 2),ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : (Fin 2 → ℤ) →₀ ℂ, ∀ x : UnitAddTorus (Fin 2),
      ‖(∑ n ∈ c.support, c n*UnitAddTorus.mFourier n x)-(f x : ℂ)‖ < ε := by
  let fC : C(UnitAddTorus (Fin 2),ℂ) := ⟨fun x => (f x : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have hcl : fC ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  change fC ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))) : Set C(UnitAddTorus (Fin 2),ℂ)) at hcl
  obtain ⟨P,hP,hDist⟩ := Metric.mem_closure_iff.mp hcl ε hε
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP
  refine ⟨c,?_⟩
  intro x
  have hb : ‖P-fC‖ < ε := by simpa only [dist_eq_norm,norm_sub_rev] using hDist
  have hx := (P-fC).norm_coe_le_norm x
  have he : (∑ n ∈ c.support, c n*UnitAddTorus.mFourier n x)=P x := by
    have hh := congrArg (fun F : C(UnitAddTorus (Fin 2),ℂ) => F x) hc
    simpa only [Finsupp.sum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul] using hh
  rw [he]
  exact hx.trans_lt hb

/-- Real and imaginary coefficients give the actual sine/cosine polynomial
used in the finite construction, uniformly on all representatives of the
rectangular torus. -/
theorem torus_test_real_polynomial_dense (Lx Ly : ℝ) (f : C(UnitAddTorus (Fin 2),ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : (Fin 2 → ℤ) →₀ ℂ, ∀ z : ℝ × ℝ,
      |(∑ n ∈ c.support,
        ((c n).re*realFourierMode Lx Ly (n 0) (n 1) false z-
        (c n).im*realFourierMode Lx Ly (n 0) (n 1) true z))-
        f (normalizedTorusPoint Lx Ly z)| < ε := by
  obtain ⟨c,hc⟩ := torus_test_complex_polynomial_dense f ε hε
  refine ⟨c,?_⟩
  intro z
  have hb := hc (normalizedTorusPoint Lx Ly z)
  have hre : ((∑ n ∈ c.support, c n*UnitAddTorus.mFourier n (normalizedTorusPoint Lx Ly z))-
      (f (normalizedTorusPoint Lx Ly z) : ℂ)).re=
      (∑ n ∈ c.support,
        ((c n).re*realFourierMode Lx Ly (n 0) (n 1) false z-
        (c n).im*realFourierMode Lx Ly (n 0) (n 1) true z))-f (normalizedTorusPoint Lx Ly z) := by
    rw [Complex.sub_re,Complex.ofReal_re]
    congr 1
    change Complex.reAddGroupHom (∑ n ∈ c.support, c n*UnitAddTorus.mFourier n (normalizedTorusPoint Lx Ly z)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    change (c n*UnitAddTorus.mFourier n (normalizedTorusPoint Lx Ly z)).re = _
    rw [Complex.mul_re,mFourier_normalized_real,mFourier_normalized_imag]
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans_lt hb
end
end LSV
