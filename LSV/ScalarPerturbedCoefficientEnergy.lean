import LSV.ScalarPerturbedDifferenceBudget

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
  {a' : ℝ × ℝ → ℝ} {ham : Measurable a'}
  {hab : ∀ t∈Icc 0 d.T,∀ x,d.amin≤a' (t,x) ∧ a' (t,x)≤d.amax}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W : Icc (0:ℝ) d.T → Ω → ℝ} {X Y : Ω → C(Icc (0:ℝ) d.T,ℝ)}

local notation "dA" => d.withScalarVariance a' ham hab

/-- A bounded random coefficient error measured along the reference path. -/
def scalarVarianceMismatchEnergy
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (a' : ℝ × ℝ → ℝ) (ham : Measurable a')
    (hab : ∀ t∈Icc 0 d.T,∀ x,d.amin≤a' (t,x) ∧ a' (t,x)≤d.amax)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  ∫ ω,(∫ s in Ioc 0 d.T,
    ((d.withScalarVariance a' ham hab).scalarVarianceAlongPath hT s (Y ω)-
      d.scalarVarianceAlongPath hT s (Y ω))^2) ∂μ

/-- Integrate a coefficient comparison with an explicit bounded error term.
All time-law integrability is derived from the equations and bounded fields. -/
theorem scalarPerturbed_field_energy
    (hX : (dA).IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : MemLp (fun ω => X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩) 2 μ)
    (F R : ℝ → Ω → ℝ)
    (hFm : Measurable (fun p : ℝ × Ω => F p.1 p.2))
    (hRm : Measurable (fun p : ℝ × Ω => R p.1 p.2))
    (BF BR c k : ℝ) (hbF : ∀ s ω,|F s ω|≤BF) (hbR : ∀ s ω,|R s ω|≤BR)
    (he : ∀ᵐ s ∂volume,∀ ω,(F s ω)^2≤
      c*(X ω (scalarTimeClamp d.T hT.le s)-Y ω (scalarTimeClamp d.T hT.le s))^2+k*(R s ω)^2)
    (t : Icc (0:ℝ) d.T) :
    (∫ ω,(∫ s in Ioc 0 t.1,(F s ω)^2) ∂μ)≤
      c*(∫ s in Ioc 0 t.1,d.scalarSolutionError hT.le μ X Y s)+
      k*(∫ ω,(∫ s in Ioc 0 t.1,(R s ω)^2) ∂μ) := by
  have hF : MemLp (fun p : ℝ × Ω => F p.1 p.2) 2 ((volume.restrict (Ioc 0 t.1)).prod μ) :=
    (memLp_const BF).mono' hFm.aestronglyMeasurable (ae_of_all _ (fun p => hbF p.1 p.2))
  have hR : MemLp (fun p : ℝ × Ω => R p.1 p.2) 2 ((volume.restrict (Ioc 0 t.1)).prod μ) :=
    (memLp_const BR).mono' hRm.aestronglyMeasurable (ae_of_all _ (fun p => hbR p.1 p.2))
  have hδ := scalarPerturbed_difference_product_integrable (hT:=hT) hX hY hW hQ hW2 h0 t.1
  conv_lhs => rw [← integral_integral_swap hF.integrable_sq]
  conv_rhs => rw [← integral_integral_swap hR.integrable_sq]
  rw [← integral_const_mul,← integral_const_mul]
  rw [← integral_add (f:=fun s => c*d.scalarSolutionError hT.le μ X Y s)
    (g:=fun s => k*(∫ ω,(R s ω)^2 ∂μ))
    (hδ.integral_prod_left.const_mul c) (hR.integrable_sq.integral_prod_left.const_mul k)]
  apply integral_mono_ae hF.integrable_sq.integral_prod_left
    ((hδ.integral_prod_left.const_mul c).add (hR.integrable_sq.integral_prod_left.const_mul k))
  filter_upwards [ae_restrict_of_ae he] with s hs
  change (∫ ω,(F s ω)^2 ∂μ)≤c*(∫ ω,(X ω (scalarTimeClamp d.T hT.le s)-
    Y ω (scalarTimeClamp d.T hT.le s))^2 ∂μ)+k*(∫ ω,(R s ω)^2 ∂μ)
  have hFs : MemLp (F s) 2 μ := (memLp_const BF).mono'
    (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hbF s))
  have hRs : MemLp (R s) 2 μ := (memLp_const BR).mono'
    (hRm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hbR s))
  have hδs := (scalarPerturbed_difference_memLp (hT:=hT) hX hY h0
    (scalarTimeClamp d.T hT.le s)).integrable_sq
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hδs.const_mul c) (hRs.integrable_sq.const_mul k)]
  exact integral_mono hFs.integrable_sq ((hδs.const_mul c).add (hRs.integrable_sq.const_mul k)) hs

theorem scalarPerturbed_variance_comparison (L : ℝ≥0)
    (hL : ∀ᵐ s ∂volume,LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin a' (s,x))) :
    ∀ᵐ s ∂volume,∀ z w : C(Icc (0:ℝ) d.T,ℝ),
      ((dA).scalarVarianceAlongPath hT.le s z-d.scalarVarianceAlongPath hT.le s w)^2≤
        2*(L:ℝ)^2*(z (scalarTimeClamp d.T hT.le s)-w (scalarTimeClamp d.T hT.le s))^2+
        2*((dA).scalarVarianceAlongPath hT.le s w-d.scalarVarianceAlongPath hT.le s w)^2 := by
  filter_upwards [hL] with s hs
  intro z w
  have hh := hs.dist_le_mul (z (scalarTimeClamp d.T hT.le s)) (w (scalarTimeClamp d.T hT.le s))
  simp only [Real.dist_eq] at hh
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  simp only [mul_pow,sq_abs] at hsq
  change ((dA).scalarVarianceAlongPath hT.le s z-(dA).scalarVarianceAlongPath hT.le s w)^2≤
    (L:ℝ)^2*(z (scalarTimeClamp d.T hT.le s)-w (scalarTimeClamp d.T hT.le s))^2 at hsq
  nlinarith [sq_nonneg ((dA).scalarVarianceAlongPath hT.le s z-
    2*(dA).scalarVarianceAlongPath hT.le s w+d.scalarVarianceAlongPath hT.le s w)]

/-- Variance energy: the coefficient mismatch is evaluated only on Y. -/
theorem scalarPerturbed_variance_energy
    (hX : (dA).IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : MemLp (fun ω => X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩) 2 μ)
    (L : ℝ≥0)
    (hL : ∀ᵐ s ∂volume,LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin a' (s,x)))
    (t : Icc (0:ℝ) d.T) :
    (∫ ω,(∫ s in Ioc 0 t.1,
      ((dA).scalarVarianceAlongPath hT.le s (X ω)-d.scalarVarianceAlongPath hT.le s (Y ω))^2) ∂μ)≤
      2*(L:ℝ)^2*(∫ s in Ioc 0 t.1,d.scalarSolutionError hT.le μ X Y s)+
      2*d.scalarVarianceMismatchEnergy hT.le a' ham hab μ Y := by
  let R := fun s ω => (dA).scalarVarianceAlongPath hT.le s (Y ω)-d.scalarVarianceAlongPath hT.le s (Y ω)
  have hRm : Measurable (fun p : ℝ × Ω => R p.1 p.2) :=
    (((dA).scalarVarianceAlongPath_measurable hT.le).comp
      (measurable_fst.prodMk (hY.measurable.comp measurable_snd))).sub hY.variance_measurable
  have hRb (s ω) : |R s ω|≤2*d.amax := by
    have h := (abs_sub _ _).trans (add_le_add ((dA).scalarVarianceAlongPath_abs_bound hT.le s (Y ω))
      (d.scalarVarianceAlongPath_abs_bound hT.le s (Y ω)))
    change |R s ω|≤d.amax+d.amax at h
    linarith
  have hF := scalarPerturbed_field_energy (hT:=hT) hX hY hW hQ hW2 h0
    (fun s ω => (dA).scalarVarianceAlongPath hT.le s (X ω)-d.scalarVarianceAlongPath hT.le s (Y ω)) R
    (hX.variance_measurable.sub hY.variance_measurable) hRm (2*d.amax) (2*d.amax) (2*(L:ℝ)^2) 2
    (fun s ω => by
      have h := (abs_sub _ _).trans (add_le_add ((dA).scalarVarianceAlongPath_abs_bound hT.le s (X ω))
        (d.scalarVarianceAlongPath_abs_bound hT.le s (Y ω)))
      change |_ - _|≤d.amax+d.amax at h
      linarith) hRb
    (by filter_upwards [scalarPerturbed_variance_comparison (d:=d) (ham:=ham) (hab:=hab) (hT:=hT) L hL] with s hs
        exact fun ω => hs (X ω) (Y ω)) t
  have hmono : (∫ ω,(∫ s in Ioc 0 t.1,(R s ω)^2) ∂μ)≤
      d.scalarVarianceMismatchEnergy hT.le a' ham hab μ Y := by
    apply integral_mono (bounded_time_law_square_integrable μ t.1 t.2.1 R hRm _ hRb)
      (bounded_time_law_square_integrable μ d.T hT.le R hRm _ hRb)
    intro ω
    apply setIntegral_mono_set (bounded_time_square_integrable d.T R hRm _ hRb ω)
      (ae_of_all _ (fun _ => sq_nonneg _))
    exact ae_of_all _ (fun s hs => ⟨hs.1,hs.2.trans t.2.2⟩)
  linarith

/-- The square-root ellipticity factor is retained exactly. -/
theorem scalarPerturbed_diffusion_energy
    (hX : (dA).IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (t : Icc (0:ℝ) d.T) :
    (∫ ω,(∫ s in Ioc 0 t.1,
      ((dA).scalarDiffusionReal hT.le s (X ω)-d.scalarDiffusionReal hT.le s (Y ω))^2) ∂μ)≤
      (1/(4*d.amin))*(∫ ω,(∫ s in Ioc 0 t.1,
        ((dA).scalarVarianceAlongPath hT.le s (X ω)-d.scalarVarianceAlongPath hT.le s (Y ω))^2) ∂μ) := by
  let F := fun s ω => (dA).scalarDiffusionReal hT.le s (X ω)-d.scalarDiffusionReal hT.le s (Y ω)
  let V := fun s ω => (dA).scalarVarianceAlongPath hT.le s (X ω)-d.scalarVarianceAlongPath hT.le s (Y ω)
  have hFm := hX.integral.integrand_measurable.sub hY.integral.integrand_measurable
  have hVm := hX.variance_measurable.sub hY.variance_measurable
  have hFb (s ω) : |F s ω|≤2*Real.sqrt d.amax := by
    have h := (abs_sub _ _).trans (add_le_add ((dA).scalarDiffusionReal_bound hT.le s (X ω))
      (d.scalarDiffusionReal_bound hT.le s (Y ω)))
    change |F s ω|≤Real.sqrt d.amax+Real.sqrt d.amax at h
    linarith
  have hVb (s ω) : |V s ω|≤2*d.amax := by
    have h := (abs_sub _ _).trans (add_le_add ((dA).scalarVarianceAlongPath_abs_bound hT.le s (X ω))
      (d.scalarVarianceAlongPath_abs_bound hT.le s (Y ω)))
    change |V s ω|≤d.amax+d.amax at h
    linarith
  rw [← integral_const_mul]
  apply integral_mono (bounded_time_law_square_integrable μ t.1 t.2.1 F hFm _ hFb)
    ((bounded_time_law_square_integrable μ t.1 t.2.1 V hVm _ hVb).const_mul _)
  intro ω
  change (∫ s in Ioc 0 t.1,(F s ω)^2)≤(1/(4*d.amin))*(∫ s in Ioc 0 t.1,(V s ω)^2)
  rw [← integral_const_mul]
  apply integral_mono (bounded_time_square_integrable t.1 F hFm _ hFb ω)
    ((bounded_time_square_integrable t.1 V hVm _ hVb ω).const_mul _)
  intro s
  have h := elliptic_sqrt_difference_square _ _ d.amin d.amin_pos
    ((dA).scalarVarianceAlongPath_bounds hT.le s (X ω)).1
    (d.scalarVarianceAlongPath_bounds hT.le s (Y ω)).1
  change (F s ω)^2≤(1/(4*d.amin))*(V s ω)^2
  change (F s ω)^2≤(V s ω)^2/(4*d.amin) at h
  convert h using 1 <;> ring

end OriginalLSVCoefficientValues
end
end LSV
