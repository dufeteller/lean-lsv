import LSV.FiniteStepEntropy

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
namespace TorusLSVData

theorem stepResidual_test_pairing (d : TorusLSVData) (pOld φ : ℝ × ℝ → ℝ)
    (hpOld : Continuous pOld) (hφ : Continuous φ) (τ : ℝ) :
    rectIntegral d.Lx d.Ly (fun x y => d.stepResidual pOld τ (x,y)*φ (x,y)) =
      rectIntegral d.Lx d.Ly (fun x y => (d.p (x,y)-pOld (x,y))*φ (x,y))/τ-
      rectIntegral d.Lx d.Ly (fun x y => φ (x,y)*d.operator (x,y)) := by
  let I := rectFunctional d.Lx d.Ly
  let f : C(ℝ × ℝ,ℝ) := ⟨fun w => (d.p w-pOld w)*φ w,(d.sp.continuous.sub hpOld).mul hφ⟩
  let g : C(ℝ × ℝ,ℝ) := ⟨fun w => φ w*d.operator w,hφ.mul d.smooth_operator.continuous⟩
  have he : rectIntegral d.Lx d.Ly (fun x y => d.stepResidual pOld τ (x,y)*φ (x,y)) =
      I ((τ⁻¹ : ℝ) • f-g) := by
    congr 1
    funext x y
    change ((d.p (x,y)-pOld (x,y))/τ-d.operator (x,y))*φ (x,y) =
      τ⁻¹*((d.p (x,y)-pOld (x,y))*φ (x,y))-φ (x,y)*d.operator (x,y)
    ring
  rw [he,map_sub,map_smul]
  change τ⁻¹*rectIntegral d.Lx d.Ly (fun x y => (d.p (x,y)-pOld (x,y))*φ (x,y))-
      rectIntegral d.Lx d.Ly (fun x y => φ (x,y)*d.operator (x,y)) = _
  ring
end TorusLSVData

namespace PeriodicLSVCoefficients
variable {ι : Type*} [Fintype ι]

theorem finiteWeakResidual_eq_actual (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (pOld : ℝ × ℝ → ℝ) (τ : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hBper : ∀ i, PeriodicXY (B i) d.Lx d.Ly)
    (hpOld : Continuous pOld) (c : ι → ℝ) (i : ι) :
    d.finiteWeakResidual q pOld τ B c i = rectIntegral d.Lx d.Ly (fun x y =>
      (d.densityData q (finiteEntropyPotential B c) hq hpq hpqper
        (finiteEntropyPotential_smooth B hB c) (finiteEntropyPotential_periodic d.Lx d.Ly B hBper c)).stepResidual
          pOld τ (x,y)*B i (x,y)) := by
  let z := finiteEntropyPotential B c
  let hz := finiteEntropyPotential_smooth B hB c
  let hpz := finiteEntropyPotential_periodic d.Lx d.Ly B hBper c
  let e := d.densityData q z hq hpq hpqper hz hpz
  change d.finiteWeakResidual q pOld τ B c i =
    rectIntegral e.Lx e.Ly (fun x y => e.stepResidual pOld τ (x,y)*B i (x,y))
  rw [e.stepResidual_test_pairing pOld (B i) hpOld (hB i).continuous τ]
  unfold finiteWeakResidual
  rw [d.exponentialWeakPairing_eq_operator q z (B i) hq hpq hpqper hz hpz (hB i) (hBper i)]
  rfl

theorem finiteWeakResidual_radial_pairing (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (pOld : ℝ × ℝ → ℝ) (τ : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hBper : ∀ i, PeriodicXY (B i) d.Lx d.Ly)
    (hpOld : Continuous pOld) (c : ι → ℝ) :
    (∑ i, c i*d.finiteWeakResidual q pOld τ B c i) = rectIntegral d.Lx d.Ly (fun x y =>
      (d.densityData q (finiteEntropyPotential B c) hq hpq hpqper
        (finiteEntropyPotential_smooth B hB c) (finiteEntropyPotential_periodic d.Lx d.Ly B hBper c)).stepResidual
          pOld τ (x,y)*finiteEntropyPotential B c (x,y)) := by
  let e := d.densityData q (finiteEntropyPotential B c) hq hpq hpqper
    (finiteEntropyPotential_smooth B hB c) (finiteEntropyPotential_periodic d.Lx d.Ly B hBper c)
  let I := rectFunctional d.Lx d.Ly
  let f (i : ι) : C(ℝ × ℝ,ℝ) := ⟨fun w => e.stepResidual pOld τ w*B i w,
    (e.stepResidual_continuous pOld hpOld τ).mul (hB i).continuous⟩
  have hsum : I (∑ i, c i • f i)=∑ i, c i*I (f i) := by simp
  have hi (i : ι) : d.finiteWeakResidual q pOld τ B c i=I (f i) :=
    d.finiteWeakResidual_eq_actual q pOld τ B hq hpq hpqper hB hBper hpOld c i
  simp_rw [hi]
  rw [← hsum]
  change rectIntegral d.Lx d.Ly (fun x y => (∑ i, c i • f i) (x,y)) = _
  congr 1
  funext x y
  simp [f,e,finiteEntropyPotential,Finset.mul_sum,mul_assoc,mul_left_comm]

/-- Actual finite residual coercivity, linked all the way to the verified
entropy inequality. The scalar step is independent input; no joint root,
positive joint solution, flux formula or entropy bound is assumed. -/
theorem finiteWeakResidual_entropy_lower (d : PeriodicLSVCoefficients)
    (dOld : TorusLSVData) (hLx : dOld.Lx=d.Lx) (hLy : dOld.Ly=d.Ly)
    (q : ℝ → ℝ) (τ ρstar : ℝ) (hτ : 0 < τ)
    (B : ι → ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hBper : ∀ i, PeriodicXY (B i) d.Lx d.Ly)
    (hscalar : ∀ x, (q x-dOld.q x)/τ=scalarForward d.a q x)
    (hρ : ∀ w, |d.rho w| ≤ ρstar) (hρstar : ρstar < 1) (c : ι → ℝ) :
    let e := d.densityData q (finiteEntropyPotential B c) hq hpq hpqper
      (finiteEntropyPotential_smooth B hB c) (finiteEntropyPotential_periodic d.Lx d.Ly B hBper c);
    -(dOld.conditionalEntropy+(∫ x in Icc 0 d.Lx, q x)*Real.log d.Ly)/τ+
      (1-ρstar)*e.dissipation/8-(2*e.sourceH+e.sourceJ/2+e.sourceHx/2)/(1-ρstar) ≤
      ∑ i, c i*d.finiteWeakResidual q dOld.p τ B c i := by
  let z := finiteEntropyPotential B c
  let hz := finiteEntropyPotential_smooth B hB c
  let hpz := finiteEntropyPotential_periodic d.Lx d.Ly B hBper c
  let e := d.densityData q z hq hpq hpqper hz hpz
  have heq : e.q=q := d.densityData_marginal q z hq hpq hpqper hz hpz
  have hOldq : marginal e.Ly dOld.p=dOld.q := by
    change marginal d.Ly dOld.p=dOld.q
    rw [← hLy]
    rfl
  have hscalar' : ∀ x, (e.q x-marginal e.Ly dOld.p x)/τ=scalarForward e.a e.q x := by
    rw [heq,hOldq]
    exact hscalar
  have hlog : Continuous (fun x => Real.log (expPartition d.Ly z x)) :=
    (expPartition_smooth d.Ly z hz).continuous.log
      (fun x => ne_of_gt (expPartition_pos d.Ly d.hLy z hz.continuous x))
  have hpair := e.stepResidual_gauge_pairing dOld.p z (fun x => Real.log (expPartition d.Ly z x))
    dOld.sp.continuous hz.continuous hlog τ hscalar' (fun w => by
      have he := d.densityData_zeta q z hq hpq hpqper hz hpz w
      change z w=e.zeta w+Real.log (expPartition d.Ly z w.1)
      linarith)
  have hb := TorusLSVData.stepResidual_radial_lower dOld e hLx hLy τ ρstar hτ hρ hρstar
  rw [heq] at hb
  rw [d.finiteWeakResidual_radial_pairing q dOld.p τ B hq hpq hpqper hB hBper dOld.sp.continuous c]
  exact hpair.symm ▸ hb
end PeriodicLSVCoefficients
end
end LSV
