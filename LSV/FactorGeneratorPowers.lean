import LSV.ActualExponentialMoments

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Both derivatives of a power, including k=0 and k=1. The second
derivative field is derived from the same primitive U, U1, U2. -/
theorem factor_power_derivatives (k : ℕ) (U U₁ U₂ : ℝ → ℝ) (y : ℝ)
    (hU : HasDerivAt U (U₁ y) y) (hU₁ : HasDerivAt U₁ (U₂ y) y) :
    HasDerivAt (fun z => (U z)^k) ((k:ℝ)*(U y)^(k-1)*U₁ y) y ∧
    HasDerivAt (fun z => (k:ℝ)*(U z)^(k-1)*U₁ z)
      ((k:ℝ)*(U y)^(k-1)*U₂ y+
        (k:ℝ)*(k-1:ℕ)*(U y)^(k-2)*(U₁ y)^2) y := by
  refine ⟨?_,?_⟩
  · convert hU.pow k using 1
  · rcases k with _ | k
    · simpa using hasDerivAt_const y (0:ℝ)
    · rcases k with _ | n
      · simpa using hU₁
      · have hd := (((hU.pow (n+1)).const_mul (n+2:ℝ)).mul hU₁)
        have h₁ : n+2-1=n+1 := by omega
        have h₂ : n+2-2=n := by omega
        convert hd using 1
        · funext z
          simp only [h₁,Nat.cast_add,Nat.cast_one,Pi.mul_apply,Pi.pow_apply]
          ring
        · simp only [h₁,h₂,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Pi.pow_apply]
          ring

theorem exponentialPartial_time_coefficient_sum
    (N : ℕ) (l : ℝ → ℝ) (l₁ U t : ℝ) (hl : HasDerivAt l l₁ t) :
    (∑ k∈Finset.range (N+2), deriv (fun s => (l s)^k/(Nat.factorial k : ℝ)) t*U^k)=
      l₁*U*exponentialPartial (N+1) (l t*U) := by
  have hd (k : ℕ) : HasDerivAt (fun s => (l s)^k/(Nat.factorial k : ℝ))
      (deriv (fun s => (l s)^k/(Nat.factorial k : ℝ)) t) t :=
    ((hl.pow k).div_const (Nat.factorial k : ℝ)).differentiableAt.hasDerivAt
  have hs := HasDerivAt.fun_sum (u:=Finset.range (N+2)) (fun k _ => (hd k).mul_const (U^k))
  have he : (fun s => ∑ k∈Finset.range (N+2), ((l s)^k/(Nat.factorial k : ℝ))*U^k)=
      fun s => exponentialPartial (N+2) (l s*U) := by
    funext s; exact (exponentialPartial_separable (N+2) (l s) U).symm
  rw [he] at hs
  have ht := (exponentialPartial_derivative (N+1) (l t*U)).comp t (hl.mul_const U)
  have hh := hs.unique ht
  nlinarith

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

theorem scalarFactorGenerator_power (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (k : ℕ) (w : ℝ × UnitAddCircle) :
    scalarFactorGenerator g (fun y => (χ y)^k) w=
      (k:ℝ)*(χ (circleFactorRepresentative g w.2))^(k-1)*scalarFactorGenerator g χ w+
      (k:ℝ)*(k-1:ℕ)*(χ (circleFactorRepresentative g w.2))^(k-2)*
        ((g.timeEta (w.1,circleFactorRepresentative g w.2))^2*
          (deriv χ (circleFactorRepresentative g w.2))^2)/2 := by
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  have hdU (y : ℝ) := (hχ.differentiable (by simp)).differentiableAt.hasDerivAt (x:=y)
  have hdU₁ (y : ℝ) := (hd.differentiable (by simp)).differentiableAt.hasDerivAt (x:=y)
  have hp (y : ℝ) := factor_power_derivatives k χ (deriv χ) (deriv (deriv χ)) y (hdU y) (hdU₁ y)
  have hfirst : deriv (fun y => (χ y)^k)=fun y => (k:ℝ)*(χ y)^(k-1)*deriv χ y :=
    funext (fun y => (hp y).1.deriv)
  unfold scalarFactorGenerator
  rw [hfirst,(hp (circleFactorRepresentative g w.2)).2.deriv]
  ring

theorem scalarFactorGenerator_const_mul (χ : ℝ → ℝ) (c : ℝ) (w : ℝ × UnitAddCircle) :
    scalarFactorGenerator g (fun y => c*χ y) w=c*scalarFactorGenerator g χ w := by
  unfold scalarFactorGenerator
  simp_rw [deriv_const_mul_field']
  ring

theorem scalarFactorGenerator_sum {ι : Type*} (I : Finset ι) (χ : ι → ℝ → ℝ)
    (hχ : ∀ i∈I, ContDiff ℝ ∞ (χ i)) (w : ℝ × UnitAddCircle) :
    scalarFactorGenerator g (fun y => ∑ i∈I, χ i y) w=
      ∑ i∈I, scalarFactorGenerator g (χ i) w := by
  have hfirst : deriv (fun y => ∑ i∈I, χ i y)=fun y => ∑ i∈I, deriv (χ i) y := by
    funext y
    exact deriv_fun_sum (fun i hi => ((hχ i hi).differentiable (by simp)).differentiableAt)
  have hsecond (y : ℝ) : deriv (fun z => ∑ i∈I, deriv (χ i) z) y=
      ∑ i∈I, deriv (deriv (χ i)) y := by
    exact deriv_fun_sum (fun i hi =>
      (((contDiff_infty_iff_deriv.mp (hχ i hi)).2).differentiable (by simp)).differentiableAt)
  unfold scalarFactorGenerator
  rw [hfirst,hsecond]
  simp only [Finset.mul_sum,Finset.sum_div,Finset.sum_add_distrib]

/-- Exact identification of the finite generator sum with the generator
of the composed exponential polynomial. This closes the finite algebra
used in the Taylor passage for the actual factor law. -/
theorem scalarFactorGenerator_exponentialPartial_sum
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (N : ℕ) (l : ℝ) (w : ℝ × UnitAddCircle) :
    scalarFactorGenerator g (fun y => exponentialPartial N (l*χ y)) w=
      ∑ k∈Finset.range N, (l^k/(Nat.factorial k : ℝ))*
        scalarFactorGenerator g (fun y => (χ y)^k) w := by
  have he : (fun y => exponentialPartial N (l*χ y))=
      (fun y => ∑ k∈Finset.range N, (l^k/(Nat.factorial k : ℝ))*(χ y)^k) := by
    funext y; exact exponentialPartial_separable N l (χ y)
  rw [he,scalarFactorGenerator_sum _ _ (fun k _ => contDiff_const.mul (hχ.pow k))]
  apply Finset.sum_congr rfl
  intro k hk
  exact scalarFactorGenerator_const_mul _ _ w

/-- The same composed polynomial has precisely the two generator jets
used in dominated convergence. This identifies the finite power sum. -/
theorem scalarFactorGenerator_exponentialPartial_jets
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (N : ℕ) (l : ℝ) (w : ℝ × UnitAddCircle) :
    scalarFactorGenerator g (fun y => exponentialPartial (N+2) (l*χ y)) w=
      l*scalarFactorGenerator g χ w*
        exponentialPartial (N+1) (l*χ (circleFactorRepresentative g w.2))+
      (l^2*(g.timeEta (w.1,circleFactorRepresentative g w.2))^2*
        (deriv χ (circleFactorRepresentative g w.2))^2/2)*
          exponentialPartial N (l*χ (circleFactorRepresentative g w.2)) := by
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  have hc (y : ℝ) := exponentialPartial_composed_derivatives N
    (fun z => l*χ z) (fun z => l*deriv χ z) (fun z => l*deriv (deriv χ) z) y
    (((hχ.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul l)
    (((hd.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul l)
  have hfirst : deriv (fun y => exponentialPartial (N+2) (l*χ y))=
      fun y => l*deriv χ y*exponentialPartial (N+1) (l*χ y) :=
    funext (fun y => (hc y).1.deriv)
  unfold scalarFactorGenerator
  rw [hfirst,(hc (circleFactorRepresentative g w.2)).2.deriv]
  ring

theorem scalarFactorGenerator_power_sum_jets
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (N : ℕ) (l : ℝ) (w : ℝ × UnitAddCircle) :
    (∑ k∈Finset.range (N+2), (l^k/(Nat.factorial k : ℝ))*
      scalarFactorGenerator g (fun y => (χ y)^k) w)=
      l*scalarFactorGenerator g χ w*
        exponentialPartial (N+1) (l*χ (circleFactorRepresentative g w.2))+
      (l^2*(g.timeEta (w.1,circleFactorRepresentative g w.2))^2*
        (deriv χ (circleFactorRepresentative g w.2))^2/2)*
          exponentialPartial N (l*χ (circleFactorRepresentative g w.2)) := by
  rw [← scalarFactorGenerator_exponentialPartial_sum χ hχ (N+2) l w]
  exact scalarFactorGenerator_exponentialPartial_jets χ hχ N l w
theorem actual_factor_taylor_source_pointwise
    (L : S.StrongDensityLimit) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (H : C(UnitAddTorus (Fin 2),ℝ))
    (hH : ∀ z, H (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=χ z.2)
    (N : ℕ) (l : ℝ → ℝ) (l₁ t : ℝ) (hl : HasDerivAt l l₁ t)
    (z : UnitAddTorus (Fin 2)) :
    (∑ k∈Finset.range (N+2),
      (deriv (fun s => (l s)^k/(Nat.factorial k : ℝ)) t*(H z)^k+
      ((l t)^k/(Nat.factorial k : ℝ))*S.torusGenerator L
        (fun w => (H (normalizedTorusPoint g.initial.Lx g.initial.Ly w))^k) (t,z)))=
    (l₁*H z+l t*scalarFactorGenerator g χ (t,z 1))*exponentialPartial (N+1) (l t*H z)+
      ((l t)^2*(g.timeEta (t,circleFactorRepresentative g (z 1)))^2*
        (deriv χ (circleFactorRepresentative g (z 1)))^2/2)*exponentialPartial N (l t*H z) := by
  have hrep : H z=χ (circleFactorRepresentative g (z 1)) := by
    have hh := hH (torusRectangleRepresentative g.initial.Lx g.initial.Ly z)
    rw [normalizedTorusPoint_representative _ _ g.initial.hLx g.initial.hLy] at hh
    exact hh
  have hpow (k : ℕ) : (fun w => (H (normalizedTorusPoint g.initial.Lx g.initial.Ly w))^k)=
      fun w => (χ w.2)^k := by
    funext w; rw [hH]
  simp_rw [hpow, S.torusGenerator_factor_closure L _ (hχ.pow _)]
  rw [Finset.sum_add_distrib,exponentialPartial_time_coefficient_sum N l l₁ (H z) t hl]
  rw [hrep,scalarFactorGenerator_power_sum_jets χ hχ N (l t) (t,z 1)]
  ring
 
/-- The Taylor test evolves under the actual constructed law. Its temporal
coefficients are the explicit Riccati profile, including at the initial trace. -/
theorem actual_factor_taylor_evolution (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (H : C(UnitAddTorus (Fin 2),ℝ))
    (hH : ContDiff ℝ ∞ (fun z => H (normalizedTorusPoint g.initial.Lx g.initial.Ly z)))
    (N : ℕ) (C η l₀ a b : ℝ) (hC : 0<C) (hl : 0<l₀)
    (ha : a∈Icc 0 g.T) (hb : b∈Icc 0 g.T) (hab : a≤b) :
    let l := factorRiccati C η l₀
    (∫ z, exponentialPartial N (l b*H z)
      ∂(S.torusLawReal hg L b : Measure (UnitAddTorus (Fin 2))))-
    (∫ z, exponentialPartial N (l a*H z)
      ∂(S.torusLawReal hg L a : Measure (UnitAddTorus (Fin 2))))=
    ∫ t in a..b, ∑ k∈Finset.range N,
      (deriv (fun s => (l s)^k/(Nat.factorial k : ℝ)) t*
        S.actualLawMoment hg L (H^k) t+
       ((l t)^k/(Nat.factorial k : ℝ))*S.actualLawGeneratorMoment hg L
        (fun z => (H (normalizedTorusPoint g.initial.Lx g.initial.Ly z))^k) t) := by
  dsimp only
  rw [S.actual_exponentialPartial_moment_sum hg L H N,
    S.actual_exponentialPartial_moment_sum hg L H N]
  have hp (i : Fin N) : ContDiff ℝ ∞
      (fun z => (H^i.val) (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) :=
    hH.pow i.val
  have hh := S.actualLawMoment_Riccati_finite_test hg L N
    (fun i => H^i.val) hp C η l₀ a b hC hl ha hb hab
  simpa only [← Fin.sum_univ_eq_sum_range,ContinuousMap.pow_apply] using hh
end SelectedFiniteDensitySequence
end
end LSV
