import LSV.ScalarSDEDifferenceBudget

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W : Icc (0:ℝ) d.T → Ω → ℝ} {X Y : Ω → C(Icc (0:ℝ) d.T,ℝ)}

/-- Fubini and time integration of a coefficient difference bound. The
position square is integrable by the preceding SDE estimate, not by a
moment assumption on the initial law. -/
theorem IsScalarItoSolution.coefficient_energy_le_error
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : ∀ᵐ ω ∂μ,X ω ⟨0,⟨le_rfl,hT.le⟩⟩=Y ω ⟨0,⟨le_rfl,hT.le⟩⟩)
    (F : ℝ → Ω → ℝ) (hm : Measurable (fun p : ℝ × Ω => F p.1 p.2))
    (C c : ℝ) (hb : ∀ s ω,|F s ω|≤C)
    (he : ∀ᵐ s ∂volume,∀ ω,(F s ω)^2≤c*
      (X ω (scalarTimeClamp d.T hT.le s)-Y ω (scalarTimeClamp d.T hT.le s))^2)
    (t : Icc (0:ℝ) d.T) :
    (∫ ω,(∫ s in Ioc 0 t.1,(F s ω)^2) ∂μ)≤c*∫ s in Ioc 0 t.1,d.scalarSolutionError hT.le μ X Y s := by
  have hF : MemLp (fun p : ℝ × Ω => F p.1 p.2) 2 ((volume.restrict (Ioc 0 t.1)).prod μ) := by
    apply (memLp_const C).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun p => hb p.1 p.2)
  have hδ := hX.difference_product_integrable (hT:=hT) hY hW hQ hW2 h0 t.1
  rw [← integral_integral_swap hF.integrable_sq,← integral_const_mul]
  apply integral_mono_ae hF.integrable_sq.integral_prod_left (hδ.integral_prod_left.const_mul c)
  filter_upwards [ae_restrict_of_ae he] with s hs
  change (∫ ω,(F s ω)^2 ∂μ)≤c*(∫ ω,(X ω (scalarTimeClamp d.T hT.le s)-Y ω (scalarTimeClamp d.T hT.le s))^2 ∂μ)
  rw [← integral_const_mul]
  have hsF : MemLp (F s) 2 μ := (memLp_const C).mono'
    ((hm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable (ae_of_all _ (hb s))
  exact integral_mono hsF.integrable_sq
    ((hX.difference_memLp (hT:=hT) hY h0 (scalarTimeClamp d.T hT.le s)).integrable_sq.const_mul c) hs

/-- A single exceptional set of times suffices for all paths and all
sample points. In particular no continuity in time is needed. -/
theorem scalarVarianceAlongPath_difference_lipschitz
    (L : ℝ≥0) (hL : ∀ᵐ s ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (s,x))) :
    ∀ᵐ s ∂volume,∀ z w : C(Icc (0:ℝ) d.T,ℝ),
      (d.scalarVarianceAlongPath hT.le s z-d.scalarVarianceAlongPath hT.le s w)^2≤
      (L:ℝ)^2*(z (scalarTimeClamp d.T hT.le s)-w (scalarTimeClamp d.T hT.le s))^2 := by
  filter_upwards [hL] with s hs
  intro z w
  have hb := hs.dist_le_mul (z (scalarTimeClamp d.T hT.le s)) (w (scalarTimeClamp d.T hT.le s))
  simp only [Real.dist_eq] at hb
  have he := pow_le_pow_left₀ (abs_nonneg _) hb 2
  simpa only [scalarVarianceAlongPath,mul_pow,sq_abs] using he

theorem IsScalarItoSolution.variance_energy_le_error
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : ∀ᵐ ω ∂μ,X ω ⟨0,⟨le_rfl,hT.le⟩⟩=Y ω ⟨0,⟨le_rfl,hT.le⟩⟩)
    (L : ℝ≥0) (hL : ∀ᵐ s ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (s,x)))
    (t : Icc (0:ℝ) d.T) :
    (∫ ω,(∫ s in Ioc 0 t.1,(d.scalarVarianceAlongPath hT.le s (X ω)-d.scalarVarianceAlongPath hT.le s (Y ω))^2) ∂μ)
      ≤(L:ℝ)^2*∫ s in Ioc 0 t.1,d.scalarSolutionError hT.le μ X Y s := by
  apply hX.coefficient_energy_le_error (hT:=hT) hY hW hQ hW2 h0 _
    (hX.variance_measurable.sub hY.variance_measurable) (2*d.amax) ((L:ℝ)^2) _ _ t
  · intro s ω
    have h := (abs_sub _ _).trans (add_le_add (d.scalarVarianceAlongPath_abs_bound hT.le s (X ω))
      (d.scalarVarianceAlongPath_abs_bound hT.le s (Y ω)))
    linarith
  · filter_upwards [scalarVarianceAlongPath_difference_lipschitz (hT:=hT) L hL] with s hs
    exact fun ω => hs (X ω) (Y ω)

theorem IsScalarItoSolution.diffusion_energy_le_error
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : ∀ᵐ ω ∂μ,X ω ⟨0,⟨le_rfl,hT.le⟩⟩=Y ω ⟨0,⟨le_rfl,hT.le⟩⟩)
    (L : ℝ≥0) (hL : ∀ᵐ s ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (s,x)))
    (t : Icc (0:ℝ) d.T) :
    (∫ ω,(∫ s in Ioc 0 t.1,(d.scalarDiffusionReal hT.le s (X ω)-d.scalarDiffusionReal hT.le s (Y ω))^2) ∂μ)
      ≤((L:ℝ)^2/(4*d.amin))*∫ s in Ioc 0 t.1,d.scalarSolutionError hT.le μ X Y s := by
  apply hX.coefficient_energy_le_error (hT:=hT) hY hW hQ hW2 h0 _
    (hX.integral.integrand_measurable.sub hY.integral.integrand_measurable)
    (2*Real.sqrt d.amax) ((L:ℝ)^2/(4*d.amin)) _ _ t
  · intro s ω
    have h := (abs_sub _ _).trans (add_le_add (d.scalarDiffusionReal_bound hT.le s (X ω))
      (d.scalarDiffusionReal_bound hT.le s (Y ω)))
    linarith
  · filter_upwards [scalarVarianceAlongPath_difference_lipschitz (hT:=hT) L hL] with s hs
    intro ω
    have he := elliptic_sqrt_difference_square _ _ d.amin d.amin_pos
      (d.scalarVarianceAlongPath_bounds hT.le s (X ω)).1 (d.scalarVarianceAlongPath_bounds hT.le s (Y ω)).1
    change (d.scalarDiffusionReal hT.le s (X ω)-d.scalarDiffusionReal hT.le s (Y ω))^2≤
      (d.scalarVarianceAlongPath hT.le s (X ω)-d.scalarVarianceAlongPath hT.le s (Y ω))^2/(4*d.amin) at he
    apply he.trans
    have hh := div_le_div_of_nonneg_right (hs (X ω) (Y ω)) (mul_nonneg (by norm_num : (0:ℝ)≤4) d.amin_pos.le)
    convert hh using 1 <;> ring

end OriginalLSVCoefficientValues
end
end LSV
