import LSV.TorusEntropy

open MeasureTheory Set
namespace LSV
noncomputable section

/-- Joint supporting-hyperplane inequality for p log(p/q), proved from the
scalar logarithm inequality. It is the temporal step used by the book, rather
than a chain rule imposed on a weak solution. -/
theorem relative_entropy_support (p₀ p₁ q₀ q₁ : ℝ)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) :
    p₁*Real.log (p₁/q₁)-p₀*Real.log (p₀/q₀) ≤
      (Real.log (p₁/q₁)+1)*(p₁-p₀)-(p₁/q₁)*(q₁-q₀) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp₁ hq₀) (mul_pos hp₀ hq₁))
  rw [Real.log_div (ne_of_gt (mul_pos hp₁ hq₀)) (ne_of_gt (mul_pos hp₀ hq₁)),
    Real.log_mul (ne_of_gt hp₁) (ne_of_gt hq₀),
    Real.log_mul (ne_of_gt hp₀) (ne_of_gt hq₁)] at hh
  have hi := mul_le_mul_of_nonneg_left hh (le_of_lt hp₀)
  rw [Real.log_div (ne_of_gt hp₁) (ne_of_gt hq₁),
    Real.log_div (ne_of_gt hp₀) (ne_of_gt hq₀)]
  have he : p₀*((p₁*q₀)/(p₀*q₁)-1) = p₁*q₀/q₁-p₀ := by
    field_simp
    <;> ring
  rw [he] at hi
  have he₂ : (p₁/q₁)*(q₁-q₀) = p₁-p₁*q₀/q₁ := by
    field_simp
    <;> ring
  rw [he₂]
  nlinarith

/-- Conditional one-step entropy inequality, with both marginals defined by
integrating the two densities. Their temporal difference cancels internally;
no derivative, mass conservation, or scalar marginal PDE is assumed. -/
theorem conditional_entropy_step (p₀ p₁ : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hc₀ : Continuous p₀) (hc₁ : Continuous p₁)
    (hp₀ : ∀ y, 0 < p₀ y) (hp₁ : ∀ y, 0 < p₁ y) :
    (∫ y in Icc 0 L, p₁ y*Real.log (p₁ y/(∫ z in Icc 0 L, p₁ z)))-
      (∫ y in Icc 0 L, p₀ y*Real.log (p₀ y/(∫ z in Icc 0 L, p₀ z))) ≤
    ∫ y in Icc 0 L, (p₁ y-p₀ y)*Real.log (p₁ y/(∫ z in Icc 0 L, p₁ z)) := by
  let q₀ := ∫ y in Icc 0 L, p₀ y
  let q₁ := ∫ y in Icc 0 L, p₁ y
  have hq₀ : 0 < q₀ := by
    simpa only [q₀,intervalIntegral.integral_of_le (le_of_lt hL),← integral_Icc_eq_integral_Ioc]
      using positive_period_integral p₀ L hL hc₀ hp₀
  have hq₁ : 0 < q₁ := by
    simpa only [q₁,intervalIntegral.integral_of_le (le_of_lt hL),← integral_Icc_eq_integral_Ioc]
      using positive_period_integral p₁ L hL hc₁ hp₁
  let l₀ := fun y => Real.log (p₀ y/q₀)
  let l₁ := fun y => Real.log (p₁ y/q₁)
  have cl₀ : Continuous l₀ := (hc₀.div_const q₀).log (fun y => ne_of_gt (div_pos (hp₀ y) hq₀))
  have cl₁ : Continuous l₁ := (hc₁.div_const q₁).log (fun y => ne_of_gt (div_pos (hp₁ y) hq₁))
  have hleft : Integrable (fun y => p₁ y*l₁ y-p₀ y*l₀ y) (volume.restrict (Icc 0 L)) :=
    ((hc₁.mul cl₁).sub (hc₀.mul cl₀)).integrableOn_Icc
  have hmain : Integrable (fun y => (p₁ y-p₀ y)*l₁ y) (volume.restrict (Icc 0 L)) :=
    ((hc₁.sub hc₀).mul cl₁).integrableOn_Icc
  have hdiff : Integrable (fun y => p₁ y-p₀ y) (volume.restrict (Icc 0 L)) :=
    (hc₁.sub hc₀).integrableOn_Icc
  have hlast : Integrable (fun y => p₁ y*((q₁-q₀)/q₁)) (volume.restrict (Icc 0 L)) :=
    (hc₁.mul_const _).integrableOn_Icc
  have hright : Integrable (fun y => (p₁ y-p₀ y)*l₁ y+(p₁ y-p₀ y)-p₁ y*((q₁-q₀)/q₁))
      (volume.restrict (Icc 0 L)) := (hmain.add hdiff).sub hlast
  have hi := integral_mono hleft hright (fun y => by
    have h := relative_entropy_support (p₀ y) (p₁ y) q₀ q₁ (hp₀ y) (hp₁ y) hq₀ hq₁
    dsimp [l₀,l₁]
    convert h using 1 <;> ring)
  have hsum : Integrable (fun y => (p₁ y-p₀ y)*l₁ y+(p₁ y-p₀ y))
      (volume.restrict (Icc 0 L)) := hmain.add hdiff
  have hi₀ : Integrable (fun y => p₀ y*l₀ y) (volume.restrict (Icc 0 L)) := (hc₀.mul cl₀).integrableOn_Icc
  have hi₁ : Integrable (fun y => p₁ y*l₁ y) (volume.restrict (Icc 0 L)) := (hc₁.mul cl₁).integrableOn_Icc
  rw [integral_sub hi₁ hi₀,integral_sub hsum hlast,integral_add hmain hdiff,
    integral_sub hc₁.integrableOn_Icc hc₀.integrableOn_Icc,integral_mul_const] at hi
  have he : q₁*((q₁-q₀)/q₁) = q₁-q₀ := by field_simp
  change _ ≤ _+(q₁-q₀)-q₁*((q₁-q₀)/q₁) at hi
  rw [he] at hi
  simpa only [add_sub_cancel_right] using hi


/-- Exact summation by parts, including both boundary terms. -/
theorem entropy_sum_by_parts (E ξ : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (E (k+1)-E k)*ξ k) =
      E N*ξ N-E 0*ξ 0-∑ k ∈ Finset.range N, E (k+1)*(ξ (k+1)-ξ k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    rw [ih]
    ring

/-- Distributional-in-time entropy bound at the discrete level. The implicit
steps need no time derivative. A compactly supported time test has ξ(0)=ξ(N)=0. -/
theorem discrete_entropy_test (E D G ξ : ℕ → ℝ) (τ c : ℝ) (N : ℕ)
    (hξ : ∀ k, 0 ≤ ξ k) (hzero : ξ 0 = 0) (hend : ξ N = 0)
    (hstep : ∀ k < N, E (k+1)-E k+τ*c*D k ≤ τ*G k) :
    -(∑ k ∈ Finset.range N, E (k+1)*(ξ (k+1)-ξ k))+
      τ*c*(∑ k ∈ Finset.range N, D k*ξ k) ≤
      τ*(∑ k ∈ Finset.range N, G k*ξ k) := by
  have hs := Finset.sum_le_sum (s := Finset.range N) (fun k hk =>
    mul_le_mul_of_nonneg_right (hstep k (Finset.mem_range.mp hk)) (hξ k))
  have he : (∑ k ∈ Finset.range N, (E (k+1)-E k+τ*c*D k)*ξ k) =
      (∑ k ∈ Finset.range N, (E (k+1)-E k)*ξ k)+
        τ*c*(∑ k ∈ Finset.range N, D k*ξ k) := by
    simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc]
  have hg : (∑ k ∈ Finset.range N, τ*G k*ξ k) = τ*(∑ k ∈ Finset.range N, G k*ξ k) := by
    simp only [← Finset.mul_sum,mul_assoc]
  rw [he,hg,entropy_sum_by_parts,hzero,hend] at hs
  simpa using hs


/-- The actual two-dimensional conditional entropy step on one fixed torus.
Both q's are derived from the same primitive densities as in the static proof. -/
theorem torus_entropy_step (d₀ d₁ : TorusLSVData)
    (hLx : d₀.Lx = d₁.Lx) (hLy : d₀.Ly = d₁.Ly) :
    rectIntegral d₁.Lx d₁.Ly (fun x y => d₁.p (x,y)*d₁.zeta (x,y))-
      rectIntegral d₀.Lx d₀.Ly (fun x y => d₀.p (x,y)*d₀.zeta (x,y)) ≤
    rectIntegral d₁.Lx d₁.Ly (fun x y => (d₁.p (x,y)-d₀.p (x,y))*d₁.zeta (x,y)) := by
  have hl : Continuous (fun x =>
      (∫ y in Icc 0 d₁.Ly, d₁.p (x,y)*d₁.zeta (x,y))-
      (∫ y in Icc 0 d₀.Ly, d₀.p (x,y)*d₀.zeta (x,y))) :=
    ((smooth_marginal _ _ (d₁.sp.mul d₁.smooth_zeta)).continuous).sub
      (smooth_marginal _ _ (d₀.sp.mul d₀.smooth_zeta)).continuous
  have hr : Continuous (fun x => ∫ y in Icc 0 d₁.Ly,
      (d₁.p (x,y)-d₀.p (x,y))*d₁.zeta (x,y)) :=
    (smooth_marginal _ _ ((d₁.sp.sub d₀.sp).mul d₁.smooth_zeta)).continuous
  have hi := integral_mono
    (show Integrable _ (volume.restrict (Icc 0 d₁.Lx)) from hl.integrableOn_Icc)
    (show Integrable _ (volume.restrict (Icc 0 d₁.Lx)) from hr.integrableOn_Icc) (fun x => by
      have hh := conditional_entropy_step (fun y => d₀.p (x,y)) (fun y => d₁.p (x,y))
        d₁.Ly d₁.hLy
        (d₀.sp.continuous.comp (continuous_const.prodMk continuous_id))
        (d₁.sp.continuous.comp (continuous_const.prodMk continuous_id))
        (fun y => d₀.pp (x,y)) (fun y => d₁.pp (x,y))
      simpa only [TorusLSVData.zeta,TorusLSVData.q,marginal,hLy] using hh)
  have h₀ : Integrable (fun x => ∫ y in Icc 0 d₀.Ly, d₀.p (x,y)*d₀.zeta (x,y))
      (volume.restrict (Icc 0 d₁.Lx)) :=
    (smooth_marginal _ _ (d₀.sp.mul d₀.smooth_zeta)).continuous.integrableOn_Icc
  have h₁ : Integrable (fun x => ∫ y in Icc 0 d₁.Ly, d₁.p (x,y)*d₁.zeta (x,y))
      (volume.restrict (Icc 0 d₁.Lx)) :=
    (smooth_marginal _ _ (d₁.sp.mul d₁.smooth_zeta)).continuous.integrableOn_Icc
  rw [integral_sub h₁ h₀] at hi
  simpa only [rectIntegral,hLx] using hi

end
end LSV
