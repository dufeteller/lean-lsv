import LSV.PlanarGenerator
import LSV.PlanarPathMartingaleTime
import LSV.PlanarContinuousPastMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- The actual generator compensation of a spatial test on canonical paths. -/
def pathGeneratorCompensated (c : PlanarCoefficientField) (φ : ℝ×ℝ→ℝ)
    (T : ℝ) (hT : 0≤T) (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) : ℝ :=
  φ (f t)-φ (f ⟨0,⟨le_rfl,hT⟩⟩)-
    planarPathCoefficientIntegral (c.generator φ) T hT t f

theorem pathGeneratorCompensated_continuous (c : PlanarCoefficientField)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (K : ℝ) (L : ℝ≥0)
    (hb : ∀ᵐs∂volume,∀z,‖c.generator φ (s,z)‖≤K)
    (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>c.generator φ (s,z)))
    (T : ℝ) (hT : 0≤T) (t : Icc (0:ℝ) T) :
    Continuous (c.pathGeneratorCompensated φ T hT t) :=
  ((hφ.continuous.comp (by fun_prop)).sub
    (hφ.continuous.comp (by fun_prop))).sub
      (planarPathCoefficientIntegral_continuous _ (c.generator_measurable φ hφ)
        K hb L hL T hT t t.2.1)

theorem pathGeneratorCompensated_past (c : PlanarCoefficientField)
    (φ : ℝ×ℝ→ℝ) (T : ℝ) (hT : 0≤T) (t : Icc (0:ℝ) T) :
    PlanarPathPast t (c.pathGeneratorCompensated φ T hT t) := by
  intro z w hw
  unfold pathGeneratorCompensated
  rw [hw t le_rfl,hw ⟨0,⟨le_rfl,hT⟩⟩ t.2.1,
    planarPathCoefficientIntegral_past (c.generator φ) T hT t z w hw]

theorem pathGeneratorCompensated_bound (c : PlanarCoefficientField)
    (φ : ℝ×ℝ→ℝ) (A K : ℝ) (hK : 0≤K) (hA : ∀z,|φ z|≤A)
    (hb : ∀ᵐs∂volume,∀z,‖c.generator φ (s,z)‖≤K)
    (T : ℝ) (hT : 0≤T) (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    |c.pathGeneratorCompensated φ T hT t f|≤2*A+T*K := by
  have hi:=(planarPathCoefficientIntegral_bound _ K hb T hT t t.2.1 f).trans
    (mul_le_mul_of_nonneg_right t.2.2 hK)
  change |φ (f t)-φ (f ⟨0,⟨le_rfl,hT⟩⟩)-
    planarPathCoefficientIntegral (c.generator φ) T hT t f|≤_
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (hA _) (hA _))) hi) |>.trans_eq (by ring)

theorem pathGeneratorCompensated_continuous_time (c : PlanarCoefficientField)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (K : ℝ) (hK : 0≤K)
    (hb : ∀ᵐs∂volume,∀z,‖c.generator φ (s,z)‖≤K)
    (T : ℝ) (hT : 0≤T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    Continuous (fun t=>c.pathGeneratorCompensated φ T hT t f) :=
  ((hφ.continuous.comp f.continuous).sub continuous_const).sub
    (planarPathCoefficientIntegral_continuous_time _ (c.generator_measurable φ hφ)
      K hK hb T hT f)

theorem pathGeneratorCompensated_zero (c : PlanarCoefficientField)
    (φ : ℝ×ℝ→ℝ) (T : ℝ) (hT : 0≤T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    c.pathGeneratorCompensated φ T hT ⟨0,⟨le_rfl,hT⟩⟩ f=0 := by
  simp [pathGeneratorCompensated,planarPathCoefficientIntegral]

/-- Narrow convergence passes the bounded past-test observations to the
same law. The vanishing residual must be proved from the discrete scheme;
it is deliberately explicit here rather than assumed to be a martingale. -/
theorem pathGeneratorCompensated_martingale_of_residuals
    (c : PlanarCoefficientField) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (A K : ℝ) (hK : 0≤K) (hA : ∀z,|φ z|≤A) (L : ℝ≥0)
    (hb : ∀ᵐs∂volume,∀z,‖c.generator φ (s,z)‖≤K)
    (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>c.generator φ (s,z)))
    (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (Pn : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hlim : Tendsto Pn atTop (𝓝 P))
    (hresidual : ∀s t : Icc (0:ℝ) T,s≤t→
      ∀F : C(Icc (0:ℝ) T,ℝ×ℝ) →ᵇ ℝ,PlanarPathPast s F→
      Tendsto (fun n=>∫f,F f*(c.pathGeneratorCompensated φ T hT t f-
        c.pathGeneratorCompensated φ T hT s f) ∂(Pn n:Measure _)) atTop (𝓝 0)) :
    Martingale (c.pathGeneratorCompensated φ T hT)
      (planarNaturalPathFiltration T) (P:Measure _) := by
  let M:=c.pathGeneratorCompensated φ T hT
  have hc (t) : Continuous (M t):=c.pathGeneratorCompensated_continuous φ hφ K L hb hL T hT t
  have hm (t f) : |M t f|≤2*A+T*K:=c.pathGeneratorCompensated_bound φ A K hK hA hb T hT t f
  apply planarPath_martingale_of_continuous_past_tests T P M hc
    (c.pathGeneratorCompensated_past φ T hT)
  · intro t
    exact Integrable.mono' (integrable_const (2*A+T*K)) (hc t).aestronglyMeasurable
      (ae_of_all _ (hm t))
  · intro s t hst F hpast
    let O:=fun f=>F f*(M t f-M s f)
    have hO:Continuous O:=F.continuous.mul ((hc t).sub (hc s))
    have hbound (f) : |O f|≤‖F‖*(2*(2*A+T*K)):=by
      dsimp [O]
      rw [abs_mul]
      apply mul_le_mul (F.norm_coe_le_norm f)
        ((abs_sub _ _).trans ((add_le_add (hm t f) (hm s f)).trans_eq (by ring)))
        (abs_nonneg _) (norm_nonneg F)
    let G : C(Icc (0:ℝ) T,ℝ×ℝ) →ᵇ ℝ:=BoundedContinuousFunction.mkOfBound
      ⟨O,hO⟩ (2*(‖F‖*(2*(2*A+T*K)))) (fun f g=>by
        change |O f-O g|≤_
        exact (abs_sub _ _).trans ((add_le_add (hbound f) (hbound g)).trans_eq (by ring)))
    have htend:=(ProbabilityMeasure.continuous_integral_boundedContinuousFunction G).continuousAt.tendsto.comp hlim
    exact tendsto_nhds_unique htend (hresidual s t hst F hpast)

end PlanarCoefficientField
end
end LSV
