import LSV.StrongWeightedProducts

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A coefficient moment under the ORIGINAL density controls the moment
under the mixed square-root density. No coefficient moment under the
calibrated flux is added. This is the Cauchy--Schwarz budget used for eta. -/
theorem weighted_sqrt_product_moment
    (f g c : Ω → ℝ) (s : ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hcm : AEStronglyMeasurable c μ)
    (hc : Integrable (fun x => |c x|^(2*s)*g x) μ) :
    Integrable (fun x => |c x|^s*(Real.sqrt (f x)*Real.sqrt (g x))) μ ∧
      (∫ x, |c x|^s*(Real.sqrt (f x)*Real.sqrt (g x)) ∂μ) ≤
        Real.sqrt (∫ x, f x ∂μ)*Real.sqrt (∫ x, |c x|^(2*s)*g x ∂μ) := by
  have hF := sqrt_memLp_two f hf hf0
  have hG := sqrt_memLp_two g hg hg0
  have hwm : AEStronglyMeasurable (fun x => |c x|^s*Real.sqrt (g x)) μ :=
    (hcm.aemeasurable.norm.pow_const s).aestronglyMeasurable.mul hG.aestronglyMeasurable
  have he : (fun x => (|c x|^s*Real.sqrt (g x))^2) =ᵐ[μ]
      (fun x => |c x|^(2*s)*g x) := by
    filter_upwards [hg0] with x hx
    change (|c x|^s*Real.sqrt (g x))^2=|c x|^(2*s)*g x
    rw [mul_pow,Real.sq_sqrt hx]
    have hr : (|c x|^s)^2 = |c x|^(2*s) := by
      calc
        (|c x|^s)^2 = (|c x|^s)^(2 : ℝ) := (Real.rpow_two _).symm
        _ = |c x|^(s*2) := (Real.rpow_mul (abs_nonneg _) s 2).symm
        _ = |c x|^(2*s) := by congr 1; ring
    rw [hr]
  have hWG : MemLp (fun x => |c x|^s*Real.sqrt (g x)) 2 μ :=
    (memLp_two_iff_integrable_sq hwm).mpr (hc.congr he.symm)
  have hi : Integrable (fun x => |c x|^s*(Real.sqrt (f x)*Real.sqrt (g x))) μ := by
    convert hF.integrable_mul hWG using 1
    ext x
    change |c x|^s*(Real.sqrt (f x)*Real.sqrt (g x)) = Real.sqrt (f x)*(|c x|^s*Real.sqrt (g x))
    ring
  have hb := real_L2_integral_product_bound _ _ hF hWG
  have hfSq : (∫ x, (Real.sqrt (f x))^2 ∂μ) = ∫ x, f x ∂μ :=
    integral_congr_ae (hf0.mono (fun x hx => Real.sq_sqrt hx))
  have hgSq : (∫ x, (|c x|^s*Real.sqrt (g x))^2 ∂μ) = ∫ x, |c x|^(2*s)*g x ∂μ :=
    integral_congr_ae he
  have hleft : (∫ x, |Real.sqrt (f x)*(|c x|^s*Real.sqrt (g x))| ∂μ) =
      ∫ x, |c x|^s*(Real.sqrt (f x)*Real.sqrt (g x)) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change |Real.sqrt (f x)*(|c x|^s*Real.sqrt (g x))| = _
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.sqrt_nonneg _)))]
      ring)
  rw [hfSq,hgSq,hleft] at hb
  exact ⟨hi,hb⟩

/-- Strong convergence of the full mixed coefficient flux, allowing an
unbounded eta. The source is exactly |c_n|^(2s) p_n for one s>1 plus the
calibrated flux masses. Density a.e. convergence and nonlinear mixed-flux
convergence are NOT premises. -/
theorem unbounded_mixed_flux_L1_tendsto
    (fn gn cn : ℕ → Ω → ℝ) (f g c : Ω → ℝ) (s CF CC : ℝ)
    (hs : 1 < s)
    (hfn : ∀ n, Integrable (fn n) μ) (hgn : ∀ n, Integrable (gn n) μ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfn0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ fn n x) (hgn0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ gn n x)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hcn : ∀ n, AEStronglyMeasurable (cn n) μ) (hcm : AEStronglyMeasurable c μ)
    (hcae : ∀ᵐ x ∂μ, Tendsto (fun n => cn n x) atTop (𝓝 (c x)))
    (hc : ∀ n, Integrable (fun x => |cn n x|^(2*s)*gn n x) μ)
    (hcb : ∀ n, (∫ x, |cn n x|^(2*s)*gn n x ∂μ) ≤ CC)
    (hfb : ∀ n, (∫ x, fn n x ∂μ) ≤ CF)
    (hft : Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0))
    (hgt : Tendsto (fun n => ∫ x, |gn n x-g x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => c x*(Real.sqrt (f x)*Real.sqrt (g x))) μ ∧
      (∀ n, Integrable (fun x => cn n x*(Real.sqrt (fn n x)*Real.sqrt (gn n x))) μ) ∧
      Tendsto (fun n => ∫ x, |cn n x*(Real.sqrt (fn n x)*Real.sqrt (gn n x))-
        c x*(Real.sqrt (f x)*Real.sqrt (g x))| ∂μ) atTop (𝓝 0) := by
  obtain ⟨hR,hRn,hRt⟩ := sqrt_product_L1_tendsto fn gn f g hfn hgn hf hg hfn0 hgn0 hf0 hg0 hft hgt
  have hmoment (n : ℕ) := weighted_sqrt_product_moment (fn n) (gn n) (cn n) s
    (hfn n) (hgn n) (hfn0 n) (hgn0 n) (hcn n) (hc n)
  have hbound (n : ℕ) :
      (∫ x, |cn n x|^s*(Real.sqrt (fn n x)*Real.sqrt (gn n x)) ∂μ) ≤ Real.sqrt CF*Real.sqrt CC := by
    apply (hmoment n).2.trans
    exact mul_le_mul (Real.sqrt_le_sqrt (hfb n)) (Real.sqrt_le_sqrt (hcb n))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact weighted_products_from_strong_L1
    (fun n x => Real.sqrt (fn n x)*Real.sqrt (gn n x)) cn
    (fun x => Real.sqrt (f x)*Real.sqrt (g x)) c s (Real.sqrt CF*Real.sqrt CC)
    hs hRn hR hcn hcm
    (fun n => ae_of_all _ (fun x => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    hcae (fun n => (hmoment n).1) hbound hRt
end
end LSV
