import LSV.ActualGaussianBalance
import LSV.Classical.ActualGaussianWeights

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Compactness gives slice integrability even at exceptional times where
the joint law need not have a density. No moment assumption is needed. -/
theorem continuous_quotient_slice_integrable (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) (t : ℝ) :
    Integrable (fun z => quotientBorelField g.initial.Lx g.initial.Ly F (t,z))
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) := by
  obtain ⟨K,_,hK⟩ := continuous_cylinder_bound 1 g.initial.Lx g.initial.Ly
    (fun w : ℝ × (ℝ × ℝ) => F (t,w.2)) (hF.comp (by fun_prop))
  have hm : Measurable (fun z => quotientBorelField g.initial.Lx g.initial.Ly F (t,z)) :=
    (quotientBorelField_measurable g.initial.Lx g.initial.Ly F hF.measurable).comp
    (measurable_const.prodMk measurable_id)
  apply (integrable_const K).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro z
  simpa only [Real.norm_eq_abs,quotientBorelField] using
    hK (0,torusRectangleRepresentative g.initial.Lx g.initial.Ly z)
      ⟨by norm_num,torusRectangleRepresentative_mem (g:=g) z⟩

theorem factor_generator_slice_integrable (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (t : ℝ) :
    Integrable (fun z => S.torusGenerator L (fun w => χ w.2) (t,z))
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) := by
  simp_rw [S.torusGenerator_factor_closure L χ hχ]
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have he := hg.eta.continuous
  have hb := hg.drift.continuous
  exact S.continuous_quotient_slice_integrable hg L
    (fun w => (g.timeEta (w.1,w.2.2))^2*deriv (deriv χ) w.2.2/2+
      g.timeDrift (w.1,w.2.2)*deriv χ w.2.2) (by fun_prop) t

/-- The finite time-source sum equals the Taylor jets of the same factor
test and coefficients. The Riccati derivative is proved, not supplied. -/
theorem actual_gaussian_taylor_source (L : S.StrongDensityLimit)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (H : C(UnitAddTorus (Fin 2),ℝ))
    (hH : ∀ z, H (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=χ z.2)
    (N : ℕ) (C η l₀ t : ℝ) (hC : 0<C) (hl : 0<l₀) (ht : 0≤t)
    (z : UnitAddTorus (Fin 2)) :
    let l := factorRiccati C η l₀
    let f := quotientBorelField g.initial.Lx g.initial.Ly
      (fun w => factorRiccatiExtension C η l₀ w.1*χ w.2.2)
    let A := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceA (g:=g) C η l₀ χ)
    let B := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceB (g:=g) C η l₀ χ)
    (∑ k∈Finset.range (N+2),
      (deriv (fun s => (l s)^k/(Nat.factorial k : ℝ)) t*(H z)^k+
       (l t)^k/(Nat.factorial k : ℝ)*S.torusGenerator L
         (fun w => (H (normalizedTorusPoint g.initial.Lx g.initial.Ly w))^k) (t,z)))=
      A (t,z)*exponentialPartial (N+1) (f (t,z))+
        B (t,z)*exponentialPartial N (f (t,z)) := by
  dsimp only
  rw [S.actual_factor_taylor_source_pointwise L χ hχ H hH N _ _ t
    (factorRiccati_derivative C η l₀ t hC hl ht)]
  have hrep := hH (torusRectangleRepresentative g.initial.Lx g.initial.Ly z)
  rw [normalizedTorusPoint_representative _ _ g.initial.hLx g.initial.hLy] at hrep
  simp only [quotientBorelField,gaussianSourceA,gaussianSourceB,
    factorRiccatiExtension_eq C η l₀ t ht,hrep]
  rfl

/-- Integration of the finite source identity, justified for every time,
including times where the joint law has no asserted density. -/
theorem actual_gaussian_taylor_source_integral (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (H : C(UnitAddTorus (Fin 2),ℝ))
    (hH : ∀ z, H (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=χ z.2)
    (N : ℕ) (C η l₀ t : ℝ) (hC : 0<C) (hl : 0<l₀) (ht : 0≤t) :
    let l := factorRiccati C η l₀
    let f := quotientBorelField g.initial.Lx g.initial.Ly
      (fun w => factorRiccatiExtension C η l₀ w.1*χ w.2.2)
    let A := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceA (g:=g) C η l₀ χ)
    let B := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceB (g:=g) C η l₀ χ)
    (∫ z, A (t,z)*exponentialPartial (N+1) (f (t,z))+
      B (t,z)*exponentialPartial N (f (t,z))
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))=
    ∑ k∈Finset.range (N+2),
      (deriv (fun s => (l s)^k/(Nat.factorial k : ℝ)) t*S.actualLawMoment hg L (H^k) t+
       (l t)^k/(Nat.factorial k : ℝ)*S.actualLawGeneratorMoment hg L
         (fun w => (H (normalizedTorusPoint g.initial.Lx g.initial.Ly w))^k) t) := by
  dsimp only
  have hp (k : ℕ) : (fun w => (H (normalizedTorusPoint g.initial.Lx g.initial.Ly w))^k)=
      fun w => (χ w.2)^k := by funext w; rw [hH]
  have hi₁ (k : ℕ) : Integrable (fun z => (H z)^k)
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) :=
    (H.continuous.pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ (k : ℕ) : Integrable (fun z => S.torusGenerator L
      (fun w => (H (normalizedTorusPoint g.initial.Lx g.initial.Ly w))^k) (t,z))
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) := by
    rw [hp]; exact S.factor_generator_slice_integrable hg L _ (hχ.pow k) t
  simp_rw [← S.actual_gaussian_taylor_source L χ hχ H hH N C η l₀ t hC hl ht]
  rw [integral_finsetSum (Finset.range (N+2))
    (f:=fun k z => deriv (fun s => (factorRiccati C η l₀ s)^k/(Nat.factorial k : ℝ)) t*(H z)^k+
      (factorRiccati C η l₀ t)^k/(Nat.factorial k : ℝ)*S.torusGenerator L
        (fun w => (H (normalizedTorusPoint g.initial.Lx g.initial.Ly w))^k) (t,z))
    (fun k _ => (hi₁ k |>.const_mul _).add (hi₂ k |>.const_mul _))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_add (hi₁ k |>.const_mul _) (hi₂ k |>.const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

/-- Actual finite balance on a time slab; all terms refer to the single
law obtained from the Fourier construction. -/
theorem actual_gaussian_taylor_balance (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (H : C(UnitAddTorus (Fin 2),ℝ))
    (hH : ∀ z, H (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=χ z.2)
    (N : ℕ) (C η l₀ a b : ℝ) (hC : 0<C) (hl : 0<l₀)
    (ha : a∈Icc 0 g.T) (hb : b∈Icc 0 g.T) (hab : a≤b) :
    let l := factorRiccati C η l₀
    let f := quotientBorelField g.initial.Lx g.initial.Ly
      (fun w => factorRiccatiExtension C η l₀ w.1*χ w.2.2)
    let A := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceA (g:=g) C η l₀ χ)
    let B := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceB (g:=g) C η l₀ χ)
    (∫ z, exponentialPartial (N+2) (l b*H z)
      ∂(S.torusLawReal hg L b : Measure (UnitAddTorus (Fin 2))))-
    (∫ z, exponentialPartial (N+2) (l a*H z)
      ∂(S.torusLawReal hg L a : Measure (UnitAddTorus (Fin 2))))=
      ∫ w in Icc a b ×ˢ univ,
        A w*exponentialPartial (N+1) (f w)+B w*exponentialPartial N (f w)
          ∂S.lawOccupation hg L := by
  dsimp only
  have hφ : ContDiff ℝ ∞ (fun z => H (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) := by
    have he : (fun z => H (normalizedTorusPoint g.initial.Lx g.initial.Ly z))=fun z => χ z.2 := funext hH
    rw [he]; exact hχ.comp contDiff_snd
  rw [S.actual_factor_taylor_evolution hg L H hφ (N+2) C η l₀ a b hC hl ha hb hab]
  have hi := (S.actual_gaussian_source_taylor_convergence hg L C η l₀ hC hl χ hχ).1 N
  rw [S.lawOccupation_interval_integral hg L _ hi a b ha hb hab]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact (S.actual_gaussian_taylor_source_integral hg L χ hχ H hH N C η l₀ t hC hl
    (ha.1.trans ht.1)).symm

/-- The exponential test identity is derived from the actual finite
balances and dominated convergence, with no supplied evolution formula. -/
theorem actual_factor_exponential_balance (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (H : C(UnitAddTorus (Fin 2),ℝ))
    (hH : ∀ z, H (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=χ z.2)
    (C η l₀ a b : ℝ) (hC : 0<C) (hl : 0<l₀)
    (ha : a∈Icc 0 g.T) (hb : b∈Icc 0 g.T) (hab : a≤b) :
    let l := factorRiccati C η l₀
    let f := quotientBorelField g.initial.Lx g.initial.Ly
      (fun w => factorRiccatiExtension C η l₀ w.1*χ w.2.2)
    let A := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceA (g:=g) C η l₀ χ)
    let B := quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceB (g:=g) C η l₀ χ)
    (∫ z, Real.exp (l b*H z) ∂(S.torusLawReal hg L b : Measure (UnitAddTorus (Fin 2))))-
    (∫ z, Real.exp (l a*H z) ∂(S.torusLawReal hg L a : Measure (UnitAddTorus (Fin 2))))=
      ∫ w in Icc a b ×ˢ univ, (A w+B w)*Real.exp (f w) ∂S.lawOccupation hg L := by
  dsimp only
  have haLim := (S.actual_exponentialPartial_moment_tendsto hg L H (factorRiccati C η l₀ a) a 2).2
  have hbLim := (S.actual_exponentialPartial_moment_tendsto hg L H (factorRiccati C η l₀ b) b 2).2
  apply tendsto_nhds_unique (hbLim.sub haLim)
  exact (S.actual_gaussian_source_interval_convergence hg L C η l₀ hC hl χ hχ a b).congr'
    (Eventually.of_forall (fun N =>
      (S.actual_gaussian_taylor_balance hg L χ hχ H hH N C η l₀ a b hC hl ha hb hab).symm))

/-- Primitive Lyapunov generator bounds imply nonincrease of the actual
exponential moment. These are bounds on coefficients and a spatial test,
not hypotheses about the law or a Gaussian moment. -/
theorem actual_factor_exponential_nonincrease (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (H : C(UnitAddTorus (Fin 2),ℝ))
    (hH : ∀ z, H (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=χ z.2)
    (C η l₀ a b : ℝ) (hC : 0<C) (hl : 0<l₀)
    (ha : a∈Icc 0 g.T) (hb : b∈Icc 0 g.T) (hab : a≤b)
    (hgen : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly,
      (g.timeEta (t,y))^2*deriv (deriv χ) y/2+g.timeDrift (t,y)*deriv χ y≤C*χ y)
    (hquad : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly,
      (g.timeEta (t,y))^2*(deriv χ y)^2≤4*η^2*χ y) :
    (∫ z, Real.exp (factorRiccati C η l₀ b*H z)
      ∂(S.torusLawReal hg L b : Measure (UnitAddTorus (Fin 2))))≤
    ∫ z, Real.exp (factorRiccati C η l₀ a*H z)
      ∂(S.torusLawReal hg L a : Measure (UnitAddTorus (Fin 2))) := by
  have he := S.actual_factor_exponential_balance hg L χ hχ H hH C η l₀ a b hC hl ha hb hab
  have hn : (∫ w in Icc a b ×ˢ univ,
      (quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceA (g:=g) C η l₀ χ) w+
       quotientBorelField g.initial.Lx g.initial.Ly (gaussianSourceB (g:=g) C η l₀ χ) w)*
      Real.exp (quotientBorelField g.initial.Lx g.initial.Ly
        (fun w => factorRiccatiExtension C η l₀ w.1*χ w.2.2) w) ∂S.lawOccupation hg L)≤0 := by
    apply integral_nonpos_of_ae
    filter_upwards [(S.lawOccupation_time_mem hg L).filter_mono (ae_mono Measure.restrict_le_self)] with w ht
    have hy := (torusRectangleRepresentative_mem (g:=g) w.2).2
    have h₁ := hgen w.1 ht _ hy
    have h₂ := hquad w.1 ht _ hy
    have hlpos := (factorRiccati_positive C η l₀ w.1 hC hl ht.1).le
    have h₃ := mul_le_mul_of_nonneg_left h₁ hlpos
    have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (factorRiccati C η l₀ w.1))
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    dsimp [quotientBorelField,gaussianSourceA,gaussianSourceB]
    rw [factorRiccatiExtension_eq C η l₀ w.1 ht.1]
    nlinarith
  dsimp only at he
  linarith

end ClassicalSelectedFiniteDensitySequence
end
end LSV
