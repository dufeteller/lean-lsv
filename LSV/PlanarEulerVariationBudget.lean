import LSV.PlanarGaussianPathIncrementMoments
import LSV.ScalarEulerBracketError

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- A deterministic finite-sum estimate, integrated under an arbitrary
measure. It is applied below to genuine increments, not positions. -/
theorem finite_variation_fourth_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ→Ω→ℝ) (hX : ∀k,Measurable (X k))
    (n : ℕ) (h C : ℝ) (hC : 0≤C)
    (hm : ∀k∈Finset.range n,(∫⁻z,ENNReal.ofReal ((X k z)^4) ∂μ)≤ENNReal.ofReal (C*h^2)) :
    (∫⁻z,ENNReal.ofReal ((h*(∑k∈Finset.range n,|X k z|))^4) ∂μ)≤
      ENNReal.ofReal (C*((n:ℝ)*h)^4*h^2) := by
  have he (z : Ω) : (h*(∑k∈Finset.range n,|X k z|))^4≤
      h^4*(n:ℝ)^3*(∑k∈Finset.range n,(X k z)^4) := by
    have hb:=pow_sum_le_card_mul_sum_pow
      (s:=Finset.range n) (f:=fun k=>|X k z|) (fun _ _=>abs_nonneg _) 3
    norm_num only [Finset.card_range,show 3+1=4 from rfl] at hb
    simp_rw [←abs_pow,abs_of_nonneg (show 0≤(X _ z)^4 by positivity)] at hb
    rw [mul_pow]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by positivity : 0≤h^4)
  calc (∫⁻z,ENNReal.ofReal ((h*(∑k∈Finset.range n,|X k z|))^4) ∂μ)
      ≤∫⁻z,ENNReal.ofReal (h^4*(n:ℝ)^3*(∑k∈Finset.range n,(X k z)^4)) ∂μ :=
        lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (he z))
    _ = ENNReal.ofReal (h^4*(n:ℝ)^3)*
        ∑k∈Finset.range n,(∫⁻z,ENNReal.ofReal ((X k z)^4) ∂μ) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0≤h^4*(n:ℝ)^3)]
      have hs (z : Ω) : ENNReal.ofReal (∑k∈Finset.range n,(X k z)^4)=
          ∑k∈Finset.range n,ENNReal.ofReal ((X k z)^4) :=
        ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)
      simp_rw [hs]
      rw [lintegral_const_mul _ (by fun_prop),lintegral_finsetSum]
      intro k _; exact ENNReal.measurable_ofReal.comp ((hX k).pow_const 4)
    _ ≤ ENNReal.ofReal (h^4*(n:ℝ)^3)*∑_k∈Finset.range n,ENNReal.ofReal (C*h^2) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum hm)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity : 0≤(n:ℝ)),
        ←ENNReal.ofReal_mul (by positivity : 0≤h^4*(n:ℝ)^3)]
      congr 1; ring

namespace PlanarCoefficientField
variable (d : PlanarCoefficientField) (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
include hε hK hbd hbc hell

theorem euler_grid_projection_fourth (h : ℝ) (hh : 0<h)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ) (hv : v=(1,0) ∨ v=(0,1))
    (k : ℕ) (hkT : ((k:ℝ)+1)*h≤T) :
    (∫⁻z,ENNReal.ofReal ((v.1*((z (k+1)).1-(z k).1)+
      v.2*((z (k+1)).2-(z k).2))^4)
      ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ)))≤
      ENNReal.ofReal (48*Real.exp (K*(Real.sqrt T+1/2))*h^2) := by
  have hb:=d.euler_polygonal_fourth_moment ε K h T hε hK hh hbd hbc hell μ₀ v hv
    (k+1) ((k:ℝ)*h) (((k:ℝ)+1)*h) (by positivity) (by nlinarith) (by simp) hkT
  have ht : ((k:ℝ)+1)*h=((k+1:ℕ):ℝ)*h := by simp
  rw [ht] at hb
  simp_rw [scalarPolygonal_grid (k+1) (k+1) le_rfl h hh.ne',
    scalarPolygonal_grid (k+1) k (Nat.le_succ _) h hh.ne'] at hb
  convert hb using 1
  · congr 1; funext z; congr 1; ring
  · congr 2; push_cast; ring

/-- The variation controlling spatial freezing tends to zero in fourth
moment, with no integrability requirement on the initial position. -/
theorem euler_grid_variation_fourth (h : ℝ) (hh : 0<h)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) (hnT : (n:ℝ)*h≤T) :
    (∫⁻z,ENNReal.ofReal ((h*(∑k∈Finset.range n,‖z (k+1)-z k‖))^4)
      ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ)))≤
      ENNReal.ofReal (2*(48*Real.exp (K*(Real.sqrt T+1/2)))*((n:ℝ)*h)^4*h^2) := by
  have hm (k : ℕ) (hk : k∈Finset.range n) :
      (∫⁻z,ENNReal.ofReal (‖z (k+1)-z k‖^4)
        ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ)))≤
        ENNReal.ofReal (2*(48*Real.exp (K*(Real.sqrt T+1/2)))*h^2) := by
    have hkT : ((k:ℝ)+1)*h≤T:=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hk) hh.le).trans hnT
    have hx:=d.euler_grid_projection_fourth ε K T hε hK hbd hbc hell h hh μ₀ (1,0) (Or.inl rfl) k hkT
    have hy:=d.euler_grid_projection_fourth ε K T hε hK hbd hbc hell h hh μ₀ (0,1) (Or.inr rfl) k hkT
    simp only [Prod.fst,Prod.snd,one_mul,zero_mul,add_zero,zero_add] at hx hy
    calc _ ≤(∫⁻z,ENNReal.ofReal (((z (k+1)).1-(z k).1)^4+((z (k+1)).2-(z k).2)^4)
        ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ))) := by
          apply lintegral_mono
          intro z
          apply ENNReal.ofReal_le_ofReal
          simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
          rcases le_total |(z (k+1)).1-(z k).1| |(z (k+1)).2-(z k).2| with hh|hh
          · rw [max_eq_right hh,←abs_pow,abs_of_nonneg (show 0≤((z (k+1)).2-(z k).2)^4 by positivity)]
            exact le_add_of_nonneg_left (by positivity)
          · rw [max_eq_left hh,←abs_pow,abs_of_nonneg (show 0≤((z (k+1)).1-(z k).1)^4 by positivity)]
            exact le_add_of_nonneg_right (by positivity)
      _ = (∫⁻z,ENNReal.ofReal (((z (k+1)).1-(z k).1)^4) ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ)))+
          (∫⁻z,ENNReal.ofReal (((z (k+1)).2-(z k).2)^4) ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ))) := by
            have hs (z : ℕ→ℝ×ℝ) :
                ENNReal.ofReal (((z (k+1)).1-(z k).1)^4+((z (k+1)).2-(z k).2)^4)=
                ENNReal.ofReal (((z (k+1)).1-(z k).1)^4)+
                  ENNReal.ofReal (((z (k+1)).2-(z k).2)^4) :=
              ENNReal.ofReal_add (by positivity) (by positivity)
            simp_rw [hs]
            rw [lintegral_add_left (by fun_prop)]
      _ ≤_ := by
        apply (add_le_add hx hy).trans_eq
        rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  have he:=finite_variation_fourth_bound (d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ))
    (fun k z=>‖z (k+1)-z k‖) (by intro k; fun_prop) n h
    (2*(48*Real.exp (K*(Real.sqrt T+1/2)))) (by positivity) hm
  simpa only [abs_of_nonneg (norm_nonneg _)] using he

end PlanarCoefficientField
end
end LSV
