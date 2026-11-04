import LSV.PlanarPathMartingaleLimitData
import LSV.ScalarMomentErrorBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- The cross product has a second moment controlled by fourth moments
of its two factors. No independence is involved. -/
theorem lintegral_sq_product_bound_of_fourth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω→ℝ) (hX : Measurable X) (hY : Measurable Y)
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hX4 : (∫⁻z,ENNReal.ofReal ((X z)^4) ∂μ)≤ENNReal.ofReal C)
    (hY4 : (∫⁻z,ENNReal.ofReal ((Y z)^4) ∂μ)≤ENNReal.ofReal D) :
    (∫⁻z,ENNReal.ofReal ((X z*Y z)^2) ∂μ)≤ENNReal.ofReal (C+D) := by
  calc (∫⁻z,ENNReal.ofReal ((X z*Y z)^2) ∂μ)
      ≤∫⁻z,ENNReal.ofReal ((X z)^4+(Y z)^4) ∂μ:=by
        apply lintegral_mono
        intro z
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_nonneg ((X z)^2-(Y z)^2),sq_nonneg (X z*Y z)]
    _=(∫⁻z,ENNReal.ofReal ((X z)^4) ∂μ)+(∫⁻z,ENNReal.ofReal ((Y z)^4) ∂μ):=by
      simp_rw [ENNReal.ofReal_add (show 0≤(X _)^4 by positivity) (show 0≤(Y _)^4 by positivity)]
      exact lintegral_add_left (by fun_prop) _
    _≤ENNReal.ofReal C+ENNReal.ofReal D:=add_le_add hX4 hY4
    _=ENNReal.ofReal (C+D):=(ENNReal.ofReal_add hC hD).symm

namespace PlanarCoefficientField

/-- Common second-moment bounds for the linear and all quadratic
martingale observations, including the mixed covariance. -/
theorem path_martingale_observation_moments (d : PlanarCoefficientField)
    (K : ℝ) (hK : 0≤K) (L : ℝ≥0)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hLd : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.drift i (s,z)))
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hLc : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.covariance i (s,z)))
    (T : ℝ) (hT : 0≤T) (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (C : ℝ) (hC : 0≤C)
    (hm : ∀i : Fin 2,∀u : Icc (0:ℝ) T,
      (∫⁻f,ENNReal.ofReal ((planarPathCoordinate i (f u)-
        planarPathCoordinate i (f ⟨0,⟨le_rfl,hT⟩⟩))^4)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤ENNReal.ofReal C)
    (s t : Icc (0:ℝ) T) (F : C(Icc (0:ℝ) T,ℝ×ℝ) →ᵇ ℝ)
    (i j : Fin 2) (k : Fin 3) :
    (∫⁻f,ENNReal.ofReal ((F f*(d.pathCompensated T hT i t f-d.pathCompensated T hT i s f))^2)
      ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
      ENNReal.ofReal (4*‖F‖^2*(1+8*(C+(T*K)^4))) ∧
    (∫⁻f,ENNReal.ofReal ((F f*(d.pathProductCompensated T hT i j k t f-
      d.pathProductCompensated T hT i j k s f))^2)
      ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
      ENNReal.ofReal (8*‖F‖^2*(2*(8*(C+(T*K)^4))+(T*K)^2)) := by
  let B:=8*(C+(T*K)^4)
  have hB : 0≤B:=by dsimp [B]; positivity
  have hM (i : Fin 2) (u : Icc (0:ℝ) T):=d.pathCompensated_continuous K L hbd hLd T hT i u
  have hA (k : Fin 3) (u : Icc (0:ℝ) T):=d.pathCovariance_continuous K L hbc hLc T hT k u
  have hQ (u : Icc (0:ℝ) T):=d.pathProductCompensated_continuous K L hbd hLd hbc hLc T hT i j k u
  have hM4 (i : Fin 2) (u : Icc (0:ℝ) T):=d.pathCompensated_fourth_bound K hK hbd T hT P i u
    (d.path_drift_integral_continuous K L hbd hLd T hT u u.2.1 i) C hC (hm i u)
  have hM2 (u : Icc (0:ℝ) T):=lintegral_sq_bound_of_fourth
    (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) _ (hM i u).measurable B hB (hM4 i u)
  have hA2 (u : Icc (0:ℝ) T) :
      (∫⁻f,ENNReal.ofReal ((d.pathCovariance T hT k u f)^2)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤ENNReal.ofReal ((T*K)^2):=by
    apply (lintegral_mono (g:=fun _=>ENNReal.ofReal ((T*K)^2)) _).trans_eq (by simp)
    intro f
    apply ENNReal.ofReal_le_ofReal
    have hs:=(sq_le_sq₀ (abs_nonneg _) (mul_nonneg hT hK)).mpr (d.pathCovariance_bound K hK hbc T hT k u f)
    simpa only [sq_abs] using hs
  have hProd2 (u : Icc (0:ℝ) T):=lintegral_sq_product_bound_of_fourth
    (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) _ _ (hM i u).measurable (hM j u).measurable
    B B hB hB (hM4 i u) (hM4 j u)
  have hQ2 (u : Icc (0:ℝ) T) :
      (∫⁻f,ENNReal.ofReal ((d.pathProductCompensated T hT i j k u f)^2)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤ENNReal.ofReal (2*(2*B+(T*K)^2)):=by
    have he:=lintegral_sq_weighted_sub_bound (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ))
      (fun f=>d.pathCompensated T hT i u f*d.pathCompensated T hT j u f)
      (d.pathCovariance T hT k u) (fun _=>1) ((hM i u).mul (hM j u)).measurable (hA k u).measurable
      1 (B+B) ((T*K)^2) (by positivity) (by positivity) (by simp) (hProd2 u) (hA2 u)
    simpa only [one_mul,one_pow,mul_one,pathProductCompensated,two_mul] using he
  constructor
  · convert lintegral_sq_weighted_sub_bound (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) _ _ F
      (hM i t).measurable (hM i s).measurable ‖F‖ (1+B) (1+B) (by positivity) (by positivity)
      F.norm_coe_le_norm (hM2 t) (hM2 s) using 1
    congr 1; dsimp [B]; ring
  · convert lintegral_sq_weighted_sub_bound (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) _ _ F
      (hQ t).measurable (hQ s).measurable ‖F‖ (2*(2*B+(T*K)^2)) (2*(2*B+(T*K)^2))
      (by positivity) (by positivity) F.norm_coe_le_norm (hQ2 t) (hQ2 s) using 1
    congr 1; dsimp [B]; ring

end PlanarCoefficientField
end
end LSV
