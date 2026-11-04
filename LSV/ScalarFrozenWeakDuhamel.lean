import LSV.ScalarFrozenDuhamelPairing
import LSV.ScalarTerminalFrozenTestApproximation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- Weak Duhamel identity for the actual narrowly continuous solution of
Fokker--Planck. Both Fubini exchanges and the terminal limit have been proved.
The only coefficient inputs are ellipticity, boundedness, Borel measurability
and spatial Lipschitz regularity almost everywhere in time. -/
theorem scalar_curve_weak_duhamel
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (t lo hi : ℝ)
    (ht : 0<t) (hlo : 0<lo)
    (hb : ∀ s∈Icc 0 t,∀ x,lo≤a (s,x) ∧ a (s,x)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun x=>a (s,x)))
    (heq : ∀ φ : ℝ → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ u∈Icc 0 t,
      (∫ x,φ x ∂(q u:Measure ℝ))=(∫ x,φ x ∂(q 0:Measure ℝ))+
        ∫ s in 0..u,∫ x,a (s,x)/2*(deriv (deriv φ) x-deriv φ x) ∂(q s:Measure ℝ))
    (f : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L f)
    (B : ℝ) (hB : 0≤B) (hfb : ∀ y,|f y|≤B) :
    (∫ x,f x ∂(q t:Measure ℝ))=
      (∫ x,(∫ y,f y*scalarTerminalFrozenGaussian a 0 t x y) ∂(q 0:Measure ℝ))+
        ∫ s in 0..t,∫ y,f y*scalarTerminalDefectLaw q a t (s,y) := by
  let r := fun n : ℕ=>t-(t/2)*(1/((n:ℝ)+1))
  have hr (n) : r n∈Ico 0 t := by
    have hn : (0:ℝ)<(n:ℝ)+1 := by positivity
    have hd : (1:ℝ)/((n:ℝ)+1)≤1 := (div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hpos : 0<(t/2)*(1/((n:ℝ)+1)) := mul_pos (by linarith) (one_div_pos.mpr hn)
    have hbd := mul_le_mul_of_nonneg_left hd (by linarith : 0≤t/2)
    constructor <;> dsimp [r] <;> linarith
  have hrt : Tendsto r atTop (𝓝 t) := by
    simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x:=t)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (t/2))
  have hl := scalarTerminalFrozenGaussian_curve_pairing_tendsto q hq a ha t lo hi ht hlo hb K hK
    f L hL B hB hfb r hr hrt
  let g := fun s=>∫ y,f y*scalarTerminalDefectLaw q a t (s,y)
  have hgi : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      (scalarTerminalDefectLaw_bounded_integrable q hq a ha t lo hi ht hlo hb K hK
        f hL.continuous.measurable B hfb).integral_prod_left
  have hgc : ContinuousOn (fun R=>∫ s in 0..R,g s) (Icc 0 t) := by
    simpa only [uIcc_of_le ht.le] using
      intervalIntegral.continuousOn_primitive_interval' hgi (a:=0) left_mem_uIcc
  have hrwithin : Tendsto r atTop (𝓝[Icc 0 t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrt,Eventually.of_forall (fun n=>⟨(hr n).1,(hr n).2.le⟩)⟩
  have hgconv := (hgc t ⟨ht.le,le_rfl⟩).tendsto.comp hrwithin
  have hrhs := hgconv.const_add
    (∫ x,(∫ y,f y*scalarTerminalFrozenGaussian a 0 t x y) ∂(q 0:Measure ℝ))
  have he (n) := scalar_curve_truncated_weak_duhamel q hq a ha (r n) t lo hi (hr n).1 (hr n).2 hlo hb K hK
    (fun φ hφ hc u hu=>heq φ hφ hc u ⟨hu.1,hu.2.trans (hr n).2.le⟩)
    f hL.continuous.measurable B hfb
  have hh := hl.congr' (Eventually.of_forall he)
  exact tendsto_nhds_unique hh hrhs

/-- Equivalent source-first order, with the exchange justified for almost
all times by the same L1 defect estimates. -/
theorem scalar_curve_weak_duhamel_source_order
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (t lo hi : ℝ)
    (ht : 0<t) (hlo : 0<lo)
    (hb : ∀ s∈Icc 0 t,∀ x,lo≤a (s,x) ∧ a (s,x)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun x=>a (s,x)))
    (heq : ∀ φ : ℝ → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ u∈Icc 0 t,
      (∫ x,φ x ∂(q u:Measure ℝ))=(∫ x,φ x ∂(q 0:Measure ℝ))+
        ∫ s in 0..u,∫ x,a (s,x)/2*(deriv (deriv φ) x-deriv φ x) ∂(q s:Measure ℝ))
    (f : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L f)
    (B : ℝ) (hB : 0≤B) (hfb : ∀ y,|f y|≤B) :
    (∫ x,f x ∂(q t:Measure ℝ))=
      (∫ x,(∫ y,f y*scalarTerminalFrozenGaussian a 0 t x y) ∂(q 0:Measure ℝ))+
        ∫ s in 0..t,∫ x,(∫ y,f y*scalarTerminalDefect a s t x y) ∂(q s:Measure ℝ) := by
  rw [scalar_curve_weak_duhamel q hq a ha t lo hi ht hlo hb K hK heq f L hL B hB hfb]
  congr 1
  simp only [intervalIntegral.integral_of_le ht.le]
  exact integral_congr_ae (scalarTerminalDefectLaw_bounded_pairing_swap_ae q a ha t lo hi hlo hb K hK
    f hL.continuous.measurable B hfb)

/-- Compact smooth tests need no separately supplied bounds or Lipschitz
constant: both follow from their compact support. -/
theorem scalar_curve_weak_duhamel_compact
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (t lo hi : ℝ)
    (ht : 0<t) (hlo : 0<lo)
    (hb : ∀ s∈Icc 0 t,∀ x,lo≤a (s,x) ∧ a (s,x)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun x=>a (s,x)))
    (heq : ∀ φ : ℝ → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ u∈Icc 0 t,
      (∫ x,φ x ∂(q u:Measure ℝ))=(∫ x,φ x ∂(q 0:Measure ℝ))+
        ∫ s in 0..u,∫ x,a (s,x)/2*(deriv (deriv φ) x-deriv φ x) ∂(q s:Measure ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x,f x ∂(q t:Measure ℝ))=
      (∫ x,(∫ y,f y*scalarTerminalFrozenGaussian a 0 t x y) ∂(q 0:Measure ℝ))+
        ∫ s in 0..t,∫ y,f y*scalarTerminalDefectLaw q a t (s,y) := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hc
  exact scalar_curve_weak_duhamel q hq a ha t lo hi ht hlo hb K hK heq f L hL
    (max B 0) (le_max_right _ _) (fun y=>(hB y).trans (le_max_left _ _))

end
end LSV
