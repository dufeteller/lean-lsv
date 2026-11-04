import LSV.ScalarFrozenGaussianWeighted

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Uniform envelope constant on a finite time interval. -/
def scalarFrozenEnvelopeConstant (lo hi T : ℝ) : ℝ :=
  Real.sqrt (8*Real.pi*hi)/Real.sqrt (4*Real.pi*lo)*Real.exp (hi*T/16)

/-- A variance and drift depending on the terminal point are controlled
by one translation-invariant Gaussian. This makes spatial convolution and
integration legitimate even though the frozen variance varies with y. -/
theorem scalarGaussian_shift_variance_envelope (lo hi T τ V x y : ℝ)
    (hlo : 0<lo) (hτ : 0<τ) (hτT : τ≤T) (hVlo : lo*τ≤V) (hVhi : V≤hi*τ) :
    gaussianPDFReal (y+V/2) (Real.toNNReal (2*V)) x≤
      scalarFrozenEnvelopeConstant lo hi T*
        gaussianPDFReal y (Real.toNNReal (4*hi*τ)) x := by
  have hV : 0<V := (mul_pos hlo hτ).trans_le hVlo
  have hhi : 0<hi := (mul_pos_iff.mp (hV.trans_le hVhi)).elim (fun h=>h.1)
    (fun h=>False.elim (not_lt_of_ge hτ.le h.2))
  have hVT : V≤hi*T := hVhi.trans (mul_le_mul_of_nonneg_left hτT hhi.le)
  have he0 : -(x-(y+V/2))^2/(4*V)≤-(x-y)^2/(8*V)+V/16 := by
    field_simp
    nlinarith [sq_nonneg (x-y-V)]
  have he1 : -(x-y)^2/(8*V)≤-(x-y)^2/(8*hi*τ) := by
    have hh := div_le_div_of_nonneg_left (sq_nonneg (x-y))
      (by positivity : 0<8*V) (by nlinarith : 8*V≤8*hi*τ)
    simpa only [neg_div] using neg_le_neg hh
  have he : -(x-(y+V/2))^2/(4*V)≤-(x-y)^2/(8*hi*τ)+hi*T/16 :=
    he0.trans (add_le_add he1 (div_le_div_of_nonneg_right hVT (by norm_num)))
  have hexp := Real.exp_le_exp.mpr he
  rw [Real.exp_add] at hexp
  have hnorm : (Real.sqrt (4*Real.pi*V))⁻¹≤
      (Real.sqrt (4*Real.pi*lo)*Real.sqrt τ)⁻¹ := by
    have hs : Real.sqrt (4*Real.pi*(lo*τ))=
        Real.sqrt (4*Real.pi*lo)*Real.sqrt τ := by
      rw [show 4*Real.pi*(lo*τ)=(4*Real.pi*lo)*τ by ring,Real.sqrt_mul (by positivity)]
    rw [← hs]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVlo (by positivity)))
  have hc0 : Real.sqrt (8*Real.pi*hi)≠0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hc1 : Real.sqrt (4*Real.pi*lo)≠0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hc2 : Real.sqrt τ≠0 := ne_of_gt (Real.sqrt_pos.mpr hτ)
  simp only [gaussianPDFReal,Real.coe_toNNReal _ (by positivity : 0≤2*V),
    Real.coe_toNNReal _ (by positivity : 0≤4*hi*τ)]
  rw [show 2*Real.pi*(2*V)=4*Real.pi*V by ring,show 2*(2*V)=4*V by ring]
  calc
    _ ≤ (Real.sqrt (4*Real.pi*lo)*Real.sqrt τ)⁻¹*
        (Real.exp (-(x-y)^2/(8*hi*τ))*Real.exp (hi*T/16)) :=
      mul_le_mul hnorm hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by
      dsimp [scalarFrozenEnvelopeConstant]
      rw [show 2*Real.pi*(4*hi*τ)=(8*Real.pi*hi)*τ by ring,
        Real.sqrt_mul (by positivity),show 2*(4*hi*τ)=8*hi*τ by ring]
      field_simp
      rw [Real.sqrt_mul (by positivity)]
      ring

end
end LSV
