import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Lower triangular square root of a symmetric planar covariance,
listed as (L11,L21,L22). -/
def planarCholesky (A C E : ℝ) : Fin 3→ℝ :=
  ![Real.sqrt A,C/Real.sqrt A,Real.sqrt (E-C^2/A)]

/-- Ellipticity controls both pivots, including the Schur complement.
The second estimate is derived by testing the original quadratic form. -/
theorem planar_elliptic_pivots (A C E ε : ℝ) (hε : 0<ε)
    (h : ∀u v : ℝ,ε*(u^2+v^2)≤A*u^2+2*C*u*v+E*v^2) :
    ε≤A ∧ ε≤E-C^2/A := by
  have ha : ε≤A:=by simpa using h 1 0
  have ha0 : 0<A:=hε.trans_le ha
  refine ⟨ha,?_⟩
  have hh:=h (-C/A) 1
  have hid : A*(-C/A)^2+2*C*(-C/A)*1+E*1^2=E-C^2/A:=by
    field_simp
    <;> ring
  rw [hid] at hh
  nlinarith [sq_nonneg (-C/A)]

/-- These are the actual three scalar covariance identities, not an
assumed matrix factorisation. -/
theorem planarCholesky_covariance (A C E : ℝ) (hA : 0<A) (hE : 0≤E-C^2/A) :
    (planarCholesky A C E 0)^2=A ∧
    planarCholesky A C E 0*planarCholesky A C E 1=C ∧
    (planarCholesky A C E 1)^2+(planarCholesky A C E 2)^2=E := by
  have hs : 0<Real.sqrt A:=Real.sqrt_pos.2 hA
  change (Real.sqrt A)^2=A ∧ Real.sqrt A*(C/Real.sqrt A)=C ∧
    (C/Real.sqrt A)^2+(Real.sqrt (E-C^2/A))^2=E
  refine ⟨Real.sq_sqrt hA.le,?_,?_⟩
  · field_simp
  · rw [div_pow,Real.sq_sqrt hA.le,Real.sq_sqrt hE]
    ring

theorem planarCholesky_measurable {X : Type*} [MeasurableSpace X]
    (A C E : X→ℝ) (hA : Measurable A) (hC : Measurable C) (hE : Measurable E)
    (i : Fin 3) : Measurable (fun x=>planarCholesky (A x) (C x) (E x) i) := by
  fin_cases i
  · exact hA.sqrt
  · exact hC.div hA.sqrt
  · exact (hE.sub ((hC.pow_const 2).div hA)).sqrt

/-- Smooth dependence of the explicit factor on the three entries in the
strictly positive-pivot region. -/
theorem planarCholesky_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A C E : X→ℝ) (x : X) {n : WithTop ℕ∞}
    (hA : ContDiffAt ℝ n A x) (hC : ContDiffAt ℝ n C x) (hE : ContDiffAt ℝ n E x)
    (ha : 0<A x) (he : 0<E x-(C x)^2/A x) (i : Fin 3) :
    ContDiffAt ℝ n (fun y=>planarCholesky (A y) (C y) (E y) i) x := by
  fin_cases i
  · exact hA.sqrt ha.ne'
  · exact hC.div (hA.sqrt ha.ne') (Real.sqrt_pos.2 ha).ne'
  · exact (hE.sub ((hC.pow 2).div hA ha.ne')).sqrt he.ne'

/-- Actual Fréchet derivatives of all three entries. -/
theorem planarCholesky_hasFDerivAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A C E : X→ℝ) (x : X) (a' c' e' : X→L[ℝ]ℝ)
    (hA : HasFDerivAt A a' x) (hC : HasFDerivAt C c' x) (hE : HasFDerivAt E e' x)
    (ha : 0<A x) (he : 0<E x-(C x)^2/A x) :
    HasFDerivAt (fun y=>planarCholesky (A y) (C y) (E y) 0)
      ((1/(2*Real.sqrt (A x))) • a') x ∧
    HasFDerivAt (fun y=>planarCholesky (A y) (C y) (E y) 1)
      ((Real.sqrt (A x))⁻¹ • c' -
        (C x/(Real.sqrt (A x))^2) • ((1/(2*Real.sqrt (A x))) • a')) x ∧
    HasFDerivAt (fun y=>planarCholesky (A y) (C y) (E y) 2)
      ((1/(2*Real.sqrt (E x-(C x)^2/A x))) •
        (e' - ((A x)⁻¹ • ((2*C x) • c') - ((C x)^2/(A x)^2) • a'))) x := by
  have hquot {f g : X→ℝ} {f' g' : X→L[ℝ]ℝ}
      (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgz : g x≠0) :
      HasFDerivAt (fun y=>f y/g y) ((g x)⁻¹ • f' - (f x/(g x)^2) • g') x := by
    have hinv := (hasDerivAt_inv hgz).comp_hasFDerivAt x hg
    convert! hf.mul hinv using 1
    ext v
    simp [Function.comp_apply,div_eq_mul_inv,smul_smul,smul_eq_mul]
    ring
  refine ⟨hA.sqrt ha.ne',hquot hC (hA.sqrt ha.ne') (Real.sqrt_pos.2 ha).ne',?_⟩
  convert (hE.sub (hquot (hC.pow 2) hA ha.ne')).sqrt he.ne' using 1 <;>
    simp [planarCholesky,div_eq_mul_inv,smul_sub,smul_smul] <;> module

end
end LSV
