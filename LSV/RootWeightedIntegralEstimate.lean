import LSV.RootGradientMoments
import LSV.WeightedHolderBudgets

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integral Holder for the exact two factors in the root-gradient estimate.
Only the first moments of the factors occur, without a supremum bound. -/
theorem integral_weighted_geometric_mean_le (E M : Ω → ℝ) (θ : ℝ)
    (hθ : 0<θ) (hθ1 : θ<1)
    (hE : Integrable E μ) (hM : Integrable M μ)
    (hE0 : ∀ᵐ x ∂μ,0≤E x) (hM0 : ∀ᵐ x ∂μ,0≤M x) :
    (∫ x,(E x)^θ*(M x)^(1-θ) ∂μ) ≤
      (∫ x,E x ∂μ)^θ*(∫ x,M x ∂μ)^(1-θ) := by
  have hB : 0<1-θ := sub_pos.mpr hθ1
  have hAB : (1/θ).HolderConjugate (1/(1-θ)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hθ).mpr hθ1,?_⟩
    simp [one_div]
  have he : (fun x => ((E x)^θ)^(1/θ))=ᵐ[μ] E := by
    filter_upwards [hE0] with x hx
    rw [← Real.rpow_mul hx,mul_one_div_cancel hθ.ne',Real.rpow_one]
  have hm : (fun x => ((M x)^(1-θ))^(1/(1-θ)))=ᵐ[μ] M := by
    filter_upwards [hM0] with x hx
    rw [← Real.rpow_mul hx,mul_one_div_cancel hB.ne',Real.rpow_one]
  have hEp := nonnegative_memLp_of_power (fun x => (E x)^θ) (1/θ)
    (one_div_pos.mpr hθ) (hE.aemeasurable.pow_const θ).aestronglyMeasurable
    (hE0.mono (fun x hx => Real.rpow_nonneg hx _)) (hE.congr he.symm)
  have hMp := nonnegative_memLp_of_power (fun x => (M x)^(1-θ)) (1/(1-θ))
    (one_div_pos.mpr hB) (hM.aemeasurable.pow_const (1-θ)).aestronglyMeasurable
    (hM0.mono (fun x hx => Real.rpow_nonneg hx _)) (hM.congr hm.symm)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hAB
    (hE0.mono (fun x hx => Real.rpow_nonneg hx θ))
    (hM0.mono (fun x hx => Real.rpow_nonneg hx (1-θ))) hEp hMp
  rw [integral_congr_ae he,integral_congr_ae hm] at hh
  simpa only [one_div_one_div] using hh

/-- Quantitative root-gradient estimate with the book's exact inverse-weight
exponent beta=r/(2-r). The zero-density set is treated explicitly. -/
theorem weighted_rootGradient_integral_estimate (p D w : Ω → ℝ) (r : ℝ)
    (hr : 1<r) (hr2 : r<2)
    (hp : ∀ᵐ x ∂μ,0≤p x) (hw : ∀ᵐ x ∂μ,0<w x)
    (hz : ∀ᵐ x ∂μ,p x=0 → D x=0)
    (hE : Integrable (fun x => w x*(D x)^2/p x) μ)
    (hM : Integrable (fun x => p x*(w x)^(-(r/(2-r)))) μ) :
    Integrable (fun x => |rootGradient (1/r) (p x) (D x)|^r) μ ∧
    (∫ x,|rootGradient (1/r) (p x) (D x)|^r ∂μ) ≤
      (1/r)^r*(∫ x,w x*(D x)^2/p x ∂μ)^(r/2)*
        (∫ x,p x*(w x)^(-(r/(2-r))) ∂μ)^(1-r/2) := by
  let E := fun x => w x*(D x)^2/p x
  let M := fun x => p x*(w x)^(-(r/(2-r)))
  have hE0 : ∀ᵐ x ∂μ,0≤E x := by
    filter_upwards [hp,hw] with x hx hy
    exact div_nonneg (mul_nonneg hy.le (sq_nonneg _)) hx
  have hM0 : ∀ᵐ x ∂μ,0≤M x := by
    filter_upwards [hp,hw] with x hx hy
    exact mul_nonneg hx (Real.rpow_nonneg hy.le _)
  have he : (fun x => |rootGradient (1/r) (p x) (D x)|^r)=ᵐ[μ]
      (fun x => (1/r)^r*((E x)^(r/2)*(M x)^(1-r/2))) := by
    filter_upwards [hp,hw,hz] with x hx hy hzx
    have hs := weak_score_identity (p x) (D x) hzx
    have hEs : p x*w x*(D x/p x)^2=E x := by
      by_cases hpx : p x=0
      · simp [E,hpx]
      · dsimp [E]; field_simp
    rw [rootGradient_power_identity r (p x) (D x/p x) (D x) hr hx hs]
    rw [mul_assoc,weighted_score_factorization (p x) (w x) (D x/p x) r hx hy (by linarith) hr2,hEs]
  have hi := integrable_weighted_geometric_mean E M (r/2) (by linarith) (by linarith)
    hE hM hE0 hM0
  refine ⟨(hi.const_mul ((1/r)^r)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul]
  have hh := integral_weighted_geometric_mean_le E M (r/2) (by linarith) (by linarith)
    hE hM hE0 hM0
  have hc : 0≤(1/r)^r := Real.rpow_nonneg (by positivity) _
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hc

end
end LSV
