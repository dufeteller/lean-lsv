import LSV.ScalarFrozenDuhamel
import LSV.ScalarFrozenDefectLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- The terminal Gaussian has a uniform L1 budget in its terminal variable;
the additional term is its proved defect of mass. -/
theorem scalarTerminalFrozenGaussian_L1_bound
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x lo hi T : ℝ)
    (hst : s<t) (hlo : 0<lo) (hT : t-s≤T)
    (hb : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ u ∂volume.restrict (Icc s t),LipschitzWith K (fun z=>a (u,z))) :
    Integrable (scalarTerminalFrozenGaussian a s t x) ∧
      (∫ y,|scalarTerminalFrozenGaussian a s t x y|)≤
        1+((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)*Real.sqrt (t-s) := by
  refine ⟨(scalarTerminalFrozenGaussian_initial_L1_bound a ha s t x lo hi T hst hlo hT hb K hK).1,?_⟩
  have he : (∫ y,|scalarTerminalFrozenGaussian a s t x y|)=∫ y,scalarTerminalFrozenGaussian a s t x y :=
    integral_congr_ae (ae_of_all _ (fun y=>abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)))
  rw [he]
  have h := scalarTerminalFrozenGaussian_mass_defect a ha s t x lo hi T hst hlo hT hb K hK
  linarith [le_abs_self ((∫ y,scalarTerminalFrozenGaussian a s t x y)-1)]

/-- Integration of the genuine truncated backward identity against a bounded
Borel terminal test. Product integrability is derived from Gaussian budgets. -/
theorem scalar_curve_truncated_weak_duhamel
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (R t lo hi : ℝ)
    (hR : 0≤R) (hRt : R<t) (hlo : 0<lo)
    (hb : ∀ s∈Icc 0 t,∀ x,lo≤a (s,x) ∧ a (s,x)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun x=>a (s,x)))
    (heq : ∀ φ : ℝ → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ u∈Icc 0 R,
      (∫ x,φ x ∂(q u:Measure ℝ))=(∫ x,φ x ∂(q 0:Measure ℝ))+
        ∫ s in 0..u,∫ x,a (s,x)/2*(deriv (deriv φ) x-deriv φ x) ∂(q s:Measure ℝ))
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hfb : ∀ y,|f y|≤B) :
    (∫ x,(∫ y,f y*scalarTerminalFrozenGaussian a R t x y) ∂(q R:Measure ℝ))=
      (∫ x,(∫ y,f y*scalarTerminalFrozenGaussian a 0 t x y) ∂(q 0:Measure ℝ))+
        ∫ s in 0..R,∫ y,f y*scalarTerminalDefectLaw q a t (s,y) := by
  have ht : 0<t := hR.trans_lt hRt
  let C := fun s=>1+((K:ℝ)/2*scalarFrozenDefectConstant lo hi t)*Real.sqrt (t-s)
  have hZm (s : ℝ) : Measurable (fun z : ℝ × ℝ=>scalarTerminalFrozenGaussian a s t z.1 z.2) :=
    (scalarTerminalFrozenGaussian_joint_measurable a ha).comp
      ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  have hZ (s) (hs : s∈Ico 0 t) (x) :
      Integrable (scalarTerminalFrozenGaussian a s t x) ∧
      (∫ y,|scalarTerminalFrozenGaussian a s t x y|)≤C s :=
    scalarTerminalFrozenGaussian_L1_bound a ha s t x lo hi t hs.2 hlo (by linarith [hs.1])
      (fun u hu=>hb u ⟨hs.1.trans hu.1,hu.2⟩) K
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1) hK)
  have hZswap (s) (hs : s∈Ico 0 t) :=
    scalar_probability_kernel_bounded_pairing (q s)
      (fun z : ℝ × ℝ=>scalarTerminalFrozenGaussian a s t z.1 z.2) (hZm s) (C s)
      (fun x=>(hZ s hs x).1) (fun x=>(hZ s hs x).2) f hf B hfb
  have hZi₀ := (scalar_probability_kernel_marginal_L1 (q 0)
    (fun z : ℝ × ℝ=>scalarTerminalFrozenGaussian a 0 t z.1 z.2) (hZm 0) (C 0)
    (fun x=>(hZ 0 ⟨le_rfl,ht⟩ x).1) (fun x=>(hZ 0 ⟨le_rfl,ht⟩ x).2)).1
  have hif₀ := hZi₀.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hfb)
  have hiH := (scalarTerminalDefectLaw_bounded_integrable q hq a ha t lo hi ht hlo hb K hK f hf B hfb).mono_measure
    (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hRt.le) le_rfl) le_rfl)
  have hiHy : Integrable (fun y=>∫ s in 0..R,f y*scalarTerminalDefectLaw q a t (s,y)) := by
    simpa only [intervalIntegral.integral_of_le hR] using hiH.integral_prod_right
  calc
    _ = ∫ y,f y*(∫ x,scalarTerminalFrozenGaussian a R t x y ∂(q R:Measure ℝ)) :=
      (hZswap R ⟨hR,hRt⟩).symm
    _ = ∫ y,(f y*(∫ x,scalarTerminalFrozenGaussian a 0 t x y ∂(q 0:Measure ℝ))+
        ∫ s in 0..R,f y*scalarTerminalDefectLaw q a t (s,y)) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun y=>by
        dsimp only
        rw [scalar_curve_terminalFrozen_identity q hq a ha R t y lo hi hR hRt hlo hb heq,mul_add,
          intervalIntegral.integral_const_mul]
        rfl)
    _ = (∫ y,f y*(∫ x,scalarTerminalFrozenGaussian a 0 t x y ∂(q 0:Measure ℝ)))+
        ∫ y,∫ s in 0..R,f y*scalarTerminalDefectLaw q a t (s,y) := integral_add hif₀ hiHy
    _ = _ := by
      rw [hZswap 0 ⟨le_rfl,ht⟩]
      congr 1
      simp_rw [intervalIntegral.integral_of_le hR]
      exact (integral_integral_swap (f:=fun s y=>f y*scalarTerminalDefectLaw q a t (s,y)) hiH).symm

end
end LSV
