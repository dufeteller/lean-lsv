import LSV.ConcreteInitialGaussianBudget

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Physical coordinates of the canonical representative on a centred torus. -/
def centeredTorusRepresentative (Lx Ly : ℝ) (z : UnitAddTorus (Fin 2)) : ℝ × ℝ :=
  let u := torusRectangleRepresentative Lx Ly z
  (u.1-Lx/2,u.2-Ly/2)

theorem centeredTorusRepresentative_measurable (Lx Ly : ℝ) :
    Measurable (centeredTorusRepresentative Lx Ly) :=
  ((torusRectangleRepresentative_measurable Lx Ly).fst.sub_const _).prodMk
    ((torusRectangleRepresentative_measurable Lx Ly).snd.sub_const _)

def centeredTorusProjection (Lx Ly : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  centeredTorusRepresentative Lx Ly
    (normalizedTorusPoint Lx Ly (z.1+Lx/2,z.2+Ly/2))

theorem centeredTorusProjection_measurable (Lx Ly : ℝ) :
    Measurable (centeredTorusProjection Lx Ly) :=
  (centeredTorusRepresentative_measurable Lx Ly).comp
    ((normalizedTorusPoint_continuous Lx Ly).measurable.comp (by fun_prop))

theorem centeredTorusProjection_eq_self (Lx Ly : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (z : ℝ × ℝ) (hz : z ∈ Ico (-Lx/2) (Lx/2) ×ˢ Ico (-Ly/2) (Ly/2)) :
    centeredTorusProjection Lx Ly z=z := by
  have hm : (z.1+Lx/2,z.2+Ly/2) ∈ Ico 0 Lx ×ˢ Ico 0 Ly := by
    constructor <;> constructor <;> dsimp only <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]
  dsimp only [centeredTorusProjection,centeredTorusRepresentative]
  rw [torusRectangleRepresentative_normalized Lx Ly hx hy _ hm]
  simp

/-- A convergent sequence is eventually inside the expanding centred
rectangle. Thus wrapping has no effect on its limit. -/
theorem centeredTorusProjection_tendsto (Lx Ly : ℕ → ℝ)
    (hx : ∀ n, 0 < Lx n) (hy : ∀ n, 0 < Ly n)
    (hLx : Tendsto Lx atTop atTop) (hLy : Tendsto Ly atTop atTop)
    (z : ℕ → ℝ × ℝ) (u : ℝ × ℝ) (hz : Tendsto z atTop (𝓝 u)) :
    Tendsto (fun n => centeredTorusProjection (Lx n) (Ly n) (z n)) atTop (𝓝 u) := by
  obtain ⟨Cx,hCx⟩ := hz.fst_nhds.abs.bddAbove_range
  obtain ⟨Cy,hCy⟩ := hz.snd_nhds.abs.bddAbove_range
  have heq : (fun n => centeredTorusProjection (Lx n) (Ly n) (z n)) =ᶠ[atTop] z := by
    filter_upwards [hLx.eventually (eventually_gt_atTop (2*Cx)),
      hLy.eventually (eventually_gt_atTop (2*Cy))] with n hnx hny
    apply centeredTorusProjection_eq_self _ _ (hx n) (hy n)
    have hb₁ := hCx (mem_range_self n)
    have hb₂ := hCy (mem_range_self n)
    constructor <;> constructor <;>
      nlinarith [(abs_le.mp hb₁).1,(abs_le.mp hb₁).2,(abs_le.mp hb₂).1,(abs_le.mp hb₂).2]
  exact hz.congr' heq.symm

/-- The mass-one rectangle density, before choosing centred representatives. -/
def gaussianInitialRectangleLaw (Lx Ly ε : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (he : 0 < ε) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨(rectangleMeasure Lx Ly).withDensity
    (fun z => ENNReal.ofReal (gaussianInitialDensity Lx Ly ε hx hy he μ₀ z)),by
    apply withDensity_probability _ _
      (continuous_rect_integrable Lx Ly (fun x y => gaussianInitialDensity Lx Ly ε hx hy he μ₀ (x,y))
        (gaussianInitialDensity_smooth Lx Ly ε hx hy he μ₀).continuous)
      (ae_of_all _ (fun z => (gaussianInitialDensity_positive Lx Ly ε hx hy he μ₀ z).le))
    exact (rectIntegral_eq_product_integral Lx Ly _
      (gaussianInitialDensity_smooth Lx Ly ε hx hy he μ₀).continuous).symm.trans
      (gaussianInitialDensity_mass Lx Ly ε hx hy he μ₀)⟩

/-- The actual initial laws on the whole space, using the book's centred
fundamental rectangles. No scalar solution is assumed in this definition. -/
def gaussianInitialCenteredLaw (Lx Ly ε : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (he : 0 < ε) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) : ProbabilityMeasure (ℝ × ℝ) :=
  (gaussianInitialRectangleLaw Lx Ly ε hx hy he μ₀).map
    (fun z : ℝ × ℝ => (z.1-Lx/2,z.2-Ly/2))

/-- Equality with the actual Gaussian coupling, including the measurable
representatives at the joins of the period. -/
theorem gaussianInitialCenteredLaw_eq_map (Lx Ly ε : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (he : 0 < ε) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    (gaussianInitialCenteredLaw Lx Ly ε hx hy he μ₀ : Measure (ℝ × ℝ))=
      Measure.map (fun w : (ℝ × ℝ) × (ℝ × ℝ) => centeredTorusProjection Lx Ly
        (w.1.1+Real.sqrt ε*w.2.1,w.1.2+Real.sqrt ε*w.2.2))
        ((μ₀ : Measure (ℝ × ℝ)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  let μ := (gaussianInitialRectangleLaw Lx Ly ε hx hy he μ₀ : Measure (ℝ × ℝ))
  have hae : (fun z => centeredTorusRepresentative Lx Ly (normalizedTorusPoint Lx Ly z)) =ᵐ[μ]
      (fun z : ℝ × ℝ => (z.1-Lx/2,z.2-Ly/2)) := by
    have hbase := torusRectangleRepresentative_inverse_ae Lx Ly hx hy
    have hw := (withDensity_absolutelyContinuous (rectangleMeasure Lx Ly)
      (fun z => ENNReal.ofReal (gaussianInitialDensity Lx Ly ε hx hy he μ₀ z))).ae_le hbase
    filter_upwards [hw] with z hz
    dsimp only [centeredTorusRepresentative]
    rw [hz]
  have hm : Measure.map (normalizedTorusPoint Lx Ly) μ=gaussianMollifiedTorusLaw Lx Ly ε μ₀ :=
    gaussianInitialDensity_torusLaw Lx Ly ε hx hy he μ₀
  change Measure.map (fun z : ℝ × ℝ => (z.1-Lx/2,z.2-Ly/2)) μ=_
  rw [← Measure.map_congr hae]
  change Measure.map (centeredTorusRepresentative Lx Ly ∘ normalizedTorusPoint Lx Ly) μ=_
  rw [← Measure.map_map (centeredTorusRepresentative_measurable _ _)
      (normalizedTorusPoint_continuous _ _).measurable,hm]
  unfold gaussianMollifiedTorusLaw
  have hQ : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => normalizedTorusPoint Lx Ly
      (w.1.1+Lx/2+Real.sqrt ε*w.2.1,w.1.2+Ly/2+Real.sqrt ε*w.2.2)) :=
    (normalizedTorusPoint_continuous _ _).measurable.comp (by fun_prop)
  rw [Measure.map_map (centeredTorusRepresentative_measurable _ _) hQ]
  congr 1
  funext w
  dsimp only [Function.comp_apply,centeredTorusProjection]
  congr 2 <;> congr 1 <;> ring

/-- Narrow convergence of the concrete centred initial densities. This holds
for every original probability law: no moment or regularity is needed for
this convergence itself. -/
theorem gaussianInitialCenteredLaw_tendsto (Lx Ly ε : ℕ → ℝ)
    (hx : ∀ n, 0 < Lx n) (hy : ∀ n, 0 < Ly n) (he : ∀ n, 0 < ε n)
    (hLx : Tendsto Lx atTop atTop) (hLy : Tendsto Ly atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0)) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    Tendsto (fun n => gaussianInitialCenteredLaw (Lx n) (Ly n) (ε n) (hx n) (hy n) (he n) μ₀)
      atTop (𝓝 μ₀) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let ν := (μ₀ : Measure (ℝ × ℝ)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))
  let P := fun n (w : (ℝ × ℝ) × (ℝ × ℝ)) => centeredTorusProjection (Lx n) (Ly n)
    (w.1.1+Real.sqrt (ε n)*w.2.1,w.1.2+Real.sqrt (ε n)*w.2.2)
  have hP (n : ℕ) : Measurable (P n) :=
    (centeredTorusProjection_measurable _ _).comp (by fun_prop)
  have hlim (w : (ℝ × ℝ) × (ℝ × ℝ)) : Tendsto (fun n => P n w) atTop (𝓝 w.1) := by
    apply centeredTorusProjection_tendsto Lx Ly hx hy hLx hLy
    have hs : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hε
    simpa only [zero_mul,add_zero] using
      (tendsto_const_nhds.add (hs.mul_const w.2.1)).prodMk_nhds
        (tendsto_const_nhds.add (hs.mul_const w.2.2))
  have ht := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => ‖f‖)
    (F := fun n w => f (P n w)) (f := fun w => f w.1)
    (fun n => (f.continuous.measurable.comp (hP n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (fun w => f.norm_coe_le_norm _))
    (ae_of_all _ (fun w => f.continuous.tendsto w.1 |>.comp (hlim w)))
  have hid (n : ℕ) : (∫ z, f z ∂(gaussianInitialCenteredLaw (Lx n) (Ly n) (ε n)
      (hx n) (hy n) (he n) μ₀ : Measure (ℝ × ℝ)))=∫ w, f (P n w) ∂ν := by
    rw [gaussianInitialCenteredLaw_eq_map,
      integral_map_of_stronglyMeasurable (hP n) f.continuous.stronglyMeasurable]
  simp_rw [hid]
  have hend : (∫ w, f w.1 ∂ν)=∫ z, f z ∂(μ₀ : Measure (ℝ × ℝ)) := by
    simp [ν,integral_fun_fst]
  rwa [hend] at ht


namespace OriginalLSVCoefficientValues

/-- The very same initial data as in the coefficient assembly, now regarded
as a probability measure in physical centred coordinates. -/
def initialCenteredLaw (d : OriginalLSVCoefficientValues) (n : ℕ)
    (lam : ℝ) (hl : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) : ProbabilityMeasure (ℝ × ℝ) :=
  gaussianInitialCenteredLaw (d.rectangleCoefficients n 0).Lx (d.rectangleCoefficients n 0).Ly
    (initialGaussianVariance n lam) (d.rectangleCoefficients n 0).hLx
    (d.rectangleCoefficients n 0).hLy (initialGaussianVariance_positive n lam hl) μ₀

theorem initialCenteredLaw_density (d : OriginalLSVCoefficientValues) (n : ℕ)
    (lam : ℝ) (hl : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let D := d.initialData n lam hl μ₀
    (d.initialCenteredLaw n lam hl μ₀ : Measure (ℝ × ℝ))=
      Measure.map (fun z : ℝ × ℝ => (z.1-D.Lx/2,z.2-D.Ly/2))
        ((rectangleMeasure D.Lx D.Ly).withDensity (fun z => ENNReal.ofReal (D.p z))) := rfl

/-- Actual initial trace for the concrete sequence, with no remaining
hypothesis of convergence or identification of its measures. -/
theorem initialCenteredLaw_tendsto (d : OriginalLSVCoefficientValues)
    (lam : ℝ) (hl : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    Tendsto (fun n => d.initialCenteredLaw n lam hl μ₀) atTop (𝓝 μ₀) := by
  have hperiod : Tendsto (fun n => 2*driftTorusRadius n) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
      (fun n => ?_) tendsto_natCast_atTop_atTop
    dsimp only [driftTorusRadius]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact gaussianInitialCenteredLaw_tendsto _ _ _
    (fun n => (d.rectangleCoefficients n 0).hLx)
    (fun n => (d.rectangleCoefficients n 0).hLy)
    (fun n => initialGaussianVariance_positive n lam hl)
    hperiod hperiod (initialGaussianVariance_tendsto lam hl) μ₀

end OriginalLSVCoefficientValues
end
end LSV
