import LSV.MartingaleCharacteristicPartition
import LSV.UniformIntervalSubdivision

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- Exact Gaussian characteristic identity tested against every bounded
observation of the past, on a finite time horizon. Neither Gaussianity nor
independence is assumed. The fourth moment budget controls the accumulated
Taylor error and has been separately derived from the original LSV data. -/
theorem martingale_unit_bracket_gaussian_characteristic {Ω : Type*}
    [MeasurableSpace Ω] (T : ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0:ℝ) T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω => (M t ω)^2-t.1) ℱ μ)
    (hM2 : ∀ t,MemLp (M t) 2 μ)
    (K : ℝ) (hK : 0≤K)
    (hfour : ∀ s t : Icc (0:ℝ) T, s≤t →
      Integrable (fun ω => (M t ω-M s ω)^4) μ ∧
      (∫ ω,(M t ω-M s ω)^4 ∂μ)≤K*(t.1-s.1)^2)
    (s t : Icc (0:ℝ) T) (hst : s≤t) (θ : ℝ)
    (H : Ω → ℂ) (hH : StronglyMeasurable[ℱ s] H)
    (C : ℝ) (hC : 0≤C) (hb : ∀ ω,‖H ω‖≤C) :
    (∫ ω,Complex.exp (Complex.I*(θ*(M t ω-M s ω):ℝ))*H ω ∂μ)=
      Complex.exp (-((θ^2*(t.1-s.1)/2:ℝ):ℂ))*(∫ ω,H ω ∂μ) := by
  let L : ℝ := t.1-s.1
  have hL : 0≤L := sub_nonneg.mpr hst
  let h : ℕ → ℝ := fun n => L/((n:ℝ)+1)
  have hh (n) : 0≤h n := div_nonneg hL (by positivity)
  have hcover (n : ℕ) : ((n:ℝ)+1)*h n=L := by dsimp [h]; field_simp
  have hlim : Tendsto h atTop (𝓝 0) := uniform_mesh_tendsto_zero L
  have hsmall : ∀ᶠ n : ℕ in atTop,θ^2*h n/2≤1 := by
    have hc : Tendsto (fun n => θ^2*h n/2) atTop (𝓝 0) := by
      simpa using (hlim.const_mul (θ^2)).div_const 2
    exact (hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).mono (fun _ hn => hn.le)
  let E : ℝ := ‖(∫ ω,Complex.exp (Complex.I*(θ*(M t ω-M s ω):ℝ))*H ω ∂μ)-
    Complex.exp (-((θ^2*L/2:ℝ):ℂ))*(∫ ω,H ω ∂μ)‖
  let err : ℕ → ℝ := fun n =>
    4*C*|θ|^3*Real.sqrt K*L*Real.sqrt (h n)+C*θ^4/4*L*h n
  have herr : Tendsto err atTop (𝓝 0) := by
    have hs : Tendsto (fun n => Real.sqrt (h n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hlim
    simpa [err] using (hs.const_mul (4*C*|θ|^3*Real.sqrt K*L)).add
      (hlim.const_mul (C*θ^4/4*L))
  have hbound : ∀ᶠ n in atTop,E≤err n := by
    filter_upwards [hsmall] with n hn
    let τ := uniformIntervalSubdivision s t hst n
    have hτ : Monotone τ := uniformIntervalSubdivision_monotone s t hst n
    have hτ0 : τ 0=s := uniformIntervalSubdivision_zero s t hst n
    have hτN : τ (n+1)=t := uniformIntervalSubdivision_end s t hst n
    have hcell (k) (hk : k<n+1) : (τ (k+1)).1-(τ k).1=h n :=
      uniformIntervalSubdivision_cell s t hst n k hk
    have hHτ : StronglyMeasurable[ℱ (τ 0)] H := by rw [hτ0]; exact hH
    have hf (k) (hk : k<n+1) :
        Integrable (fun ω => (M (τ (k+1)) ω-M (τ k) ω)^4) μ ∧
        (∫ ω,(M (τ (k+1)) ω-M (τ k) ω)^4 ∂μ)≤K*(h n)^2 := by
      simpa only [hcell k hk] using hfour (τ k) (τ (k+1)) (hτ (Nat.le_succ k))
    have hi := martingale_unit_bracket_characteristic_partition μ ℱ M hM
      (fun t => t.1) hQ hM2 τ hτ (n+1) (h n) (hh n) hcell K θ hK hn hf H hHτ C hC hb
    rw [hτ0,hτN,Nat.cast_add,Nat.cast_one,hcover] at hi
    change E≤_ at hi
    apply hi.trans_eq
    dsimp [err]
    calc
      ((n:ℝ)+1)*(4*C*|θ|^3*Real.sqrt K*h n*Real.sqrt (h n)+C*(θ^2*h n/2)^2) =
        4*C*|θ|^3*Real.sqrt K*(((n:ℝ)+1)*h n)*Real.sqrt (h n)+
          C*θ^4/4*(((n:ℝ)+1)*h n)*h n := by ring
      _ = _ := by rw [hcover]
  have hE : E≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds herr hbound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hE (norm_nonneg _)))

end
end LSV
