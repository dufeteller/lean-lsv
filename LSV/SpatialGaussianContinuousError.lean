import LSV.SpatialGaussianProbabilityCurve
import LSV.SpatialGaussianLawL1
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Gaussian integration written on a single fixed probability space. -/
theorem spatialGaussianKernel_pairing_affine (A:ℝ) (hA:0<A) (x:ℝ×ℝ)
    (φ:(ℝ×ℝ)→ᵇℝ) :
    (∫z,spatialGaussianKernel A (z-x)*φ z)=
      ∫g,φ (x+Real.sqrt A • g) ∂(spatialStandardGaussian:Measure (ℝ×ℝ)) := by
  rw [←integral_map_of_stronglyMeasurable
    (μ:=(spatialStandardGaussian:Measure (ℝ×ℝ)))
      (by fun_prop : Measurable (fun g:ℝ×ℝ=>x+Real.sqrt A • g))
        φ.continuous.stronglyMeasurable,spatialStandardGaussian_affine_density A hA x]
  exact (integral_withDensity_ofReal volume (fun z=>spatialGaussianKernel A (z-x))
    ((spatialGaussianKernel_continuous A).comp (continuous_id.sub continuous_const)).measurable.aemeasurable
    (ae_of_all _ (fun z=>(spatialGaussianKernel_positive A hA (z-x)).le)) φ).symm

/-- Moving an arbitrary original point by an independent Gaussian changes
a bounded continuous test by a vanishing mean absolute amount. The law
of the original point need not have any moments. -/
theorem spatialGaussian_continuous_increment_tendsto_zero
    (μ:ProbabilityMeasure (ℝ×ℝ)) (g:(ℝ×ℝ)→ᵇℝ)
    (A:ℕ→ℝ) (hA:∀m,0<A m) (hlim:Tendsto A atTop (𝓝 0)) :
    Tendsto (fun m=>∫y,(∫z,spatialGaussianKernel (A m) (z-y)*|g y-g z|)
      ∂(μ:Measure (ℝ×ℝ))) atTop (𝓝 0) := by
  let ν := (μ:Measure (ℝ×ℝ)).prod (spatialStandardGaussian:Measure (ℝ×ℝ))
  let H := fun (m:ℕ) (w:(ℝ×ℝ)×(ℝ×ℝ))=>|g w.1-g (w.1+Real.sqrt (A m) • w.2)|
  have hbound (m) (w) : ‖H m w‖≤2*‖g‖ := by
    dsimp only [H]
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans ((add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)).trans_eq (by ring))
  have hm (m) : Measurable (H m) := by dsimp [H]; fun_prop
  have hi (m) : Integrable (H m) ν :=
    (integrable_const (2*‖g‖)).mono' (hm m).aestronglyMeasurable (ae_of_all _ (hbound m))
  have hconv : ∀w,Tendsto (fun m=>H m w) atTop (𝓝 0) := by
    intro w
    have hc : Continuous (fun a:ℝ=>|g w.1-g (w.1+Real.sqrt a • w.2)|) := by fun_prop
    simpa [H,Function.comp_def] using hc.continuousAt.tendsto.comp hlim
  have ht := tendsto_integral_of_dominated_convergence (μ:=ν) (bound:=fun _=>2*‖g‖)
    (fun m=>(hm m).aestronglyMeasurable) (integrable_const _)
      (fun m=>ae_of_all _ (hbound m)) (ae_of_all _ hconv)
  have he (m) : (∫y,(∫z,spatialGaussianKernel (A m) (z-y)*|g y-g z|)
      ∂(μ:Measure (ℝ×ℝ)))=∫w,H m w ∂ν := by
    rw [integral_prod _ (hi m)]
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by
      let φ:(ℝ×ℝ)→ᵇℝ := BoundedContinuousFunction.mkOfBound
        ⟨fun z=>|g y-g z|,by fun_prop⟩ (4*‖g‖) (fun z w=>by
          change abs (abs (g y-g z)-abs (g y-g w))≤4*‖g‖
          have hb (v:ℝ×ℝ) : |g y-g v|≤2*‖g‖ :=
            (abs_sub _ _).trans ((add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)).trans_eq (by ring))
          exact (abs_sub _ _).trans (by rw [abs_abs,abs_abs]; linarith [hb z,hb w]))
      exact spatialGaussianKernel_pairing_affine (A m) (hA m) y φ)
  simp_rw [he]
  simpa using ht

/-- The error of Gaussian averaging a bounded continuous coefficient is
controlled by the mean oscillation under the actual Gaussian coupling. -/
theorem spatialGaussian_continuous_commutator_bound
    (μ:ProbabilityMeasure (ℝ×ℝ)) (g:(ℝ×ℝ)→ᵇℝ) (A:ℝ) (hA:0<A) :
    Integrable (fun z=>spatialGaussianLawWeight μ A g z-g z*spatialGaussianLawDensity μ A z) volume ∧
      (∫z,|spatialGaussianLawWeight μ A g z-g z*spatialGaussianLawDensity μ A z|)≤
        ∫y,(∫z,spatialGaussianKernel A (z-y)*|g y-g z|) ∂(μ:Measure (ℝ×ℝ)) := by
  let K := fun w:(ℝ×ℝ)×(ℝ×ℝ)=>spatialGaussianKernel A (w.2-w.1)
  have hKm : Measurable K := (spatialGaussianKernel_continuous A).measurable.comp
    (measurable_snd.sub measurable_fst)
  have hrow (y:ℝ×ℝ) : (∫z,‖K (y,z)‖)=1 := by
    dsimp only [K]
    simp_rw [Real.norm_of_nonneg (spatialGaussianKernel_positive A hA _).le]
    rw [integral_sub_right_eq_self]
    exact (spatialGaussianKernel_integrable_mass A hA).2
  have hKi : Integrable K ((μ:Measure (ℝ×ℝ)).prod volume) :=
    (integrable_prod_iff hKm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun y=>(spatialGaussianKernel_integrable_mass A hA).1.comp_sub_right y),
        by simp_rw [hrow]; exact integrable_const 1⟩
  let H := fun w:(ℝ×ℝ)×(ℝ×ℝ)=>(g w.1-g w.2)*K w
  have hHb (w:(ℝ×ℝ)×(ℝ×ℝ)) : ‖g w.1-g w.2‖≤2*‖g‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)).trans_eq (by ring))
  have hHi : Integrable H ((μ:Measure (ℝ×ℝ)).prod volume) :=
    hKi.bdd_mul ((g.continuous.measurable.comp measurable_fst).sub
      (g.continuous.measurable.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ hHb)
  have hgi : Integrable g (μ:Measure (ℝ×ℝ)) := g.integrable (μ:=(μ:Measure (ℝ×ℝ)))
  have hrepr (z:ℝ×ℝ) : (∫y,H (y,z) ∂(μ:Measure (ℝ×ℝ)))=
      spatialGaussianLawWeight μ A g z-g z*spatialGaussianLawDensity μ A z := by
    have h₁ := spatialGaussianLawWeight_slice_integrable μ A hA g hgi z
    have h₂ := spatialGaussianLawWeight_slice_integrable μ A hA (fun _=>1) (integrable_const 1) z
    simp only [mul_one] at h₂
    calc
      _ = ∫y,(spatialGaussianKernel A (z-y)*g y-g z*spatialGaussianKernel A (z-y))
          ∂(μ:Measure (ℝ×ℝ)) := by apply integral_congr_ae; exact ae_of_all _ (fun y=>by dsimp [H,K]; ring)
      _ = _ := by
        rw [integral_sub h₁ (h₂.const_mul (g z)),integral_const_mul]
        simp [spatialGaussianLawWeight,spatialGaussianLawDensity]
  have hnorm (y z:ℝ×ℝ) : |H (y,z)|=spatialGaussianKernel A (z-y)*|g y-g z| := by
    dsimp [H,K]
    rw [abs_mul,abs_of_pos (spatialGaussianKernel_positive A hA _),mul_comm]
  refine ⟨hHi.integral_prod_right.congr (ae_of_all _ hrepr),?_⟩
  calc
    _ = ∫z,|∫y,H (y,z) ∂(μ:Measure (ℝ×ℝ))| := by simp_rw [hrepr]
    _ ≤ ∫z,(∫y,|H (y,z)| ∂(μ:Measure (ℝ×ℝ))) :=
      integral_mono hHi.integral_prod_right.abs hHi.abs.integral_prod_right
        (fun _=>abs_integral_le_integral_abs)
    _ = ∫y,(∫z,|H (y,z)|) ∂(μ:Measure (ℝ×ℝ)) := (integral_integral_swap hHi.abs).symm
    _ = _ := by simp_rw [hnorm]

/-- The Gaussian quotient commutator vanishes in L1 of its true marginal
density. No lower bound on that density is needed. -/
theorem spatialGaussian_continuous_commutator_tendsto_zero
    (μ:ProbabilityMeasure (ℝ×ℝ)) (g:(ℝ×ℝ)→ᵇℝ)
    (A:ℕ→ℝ) (hA:∀m,0<A m) (hlim:Tendsto A atTop (𝓝 0)) :
    Tendsto (fun m=>∫z,|spatialGaussianLawWeight μ (A m) g z-
      g z*spatialGaussianLawDensity μ (A m) z|) atTop (𝓝 0) := by
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>abs_nonneg _))
    (fun m=>(spatialGaussian_continuous_commutator_bound μ g (A m) (hA m)).2)
    (spatialGaussian_continuous_increment_tendsto_zero μ g A hA hlim)

/-- The commutator budget is uniformly bounded without moments, also
when the variance tends to zero. -/
theorem spatialGaussian_continuous_commutator_uniform_bound
    (μ:ProbabilityMeasure (ℝ×ℝ)) (g:(ℝ×ℝ)→ᵇℝ) (A:ℝ) (hA:0<A) :
    (∫z,|spatialGaussianLawWeight μ A g z-g z*spatialGaussianLawDensity μ A z|)≤2*‖g‖ := by
  have hg := spatialGaussianLawWeight_integrable_norm_le μ A hA g
    (g.integrable (μ:=(μ:Measure (ℝ×ℝ))))
  have hd := spatialGaussianLawDensity_integrable_mass μ A hA
  have hip : Integrable (fun z=>g z*spatialGaussianLawDensity μ A z) volume :=
    hd.1.bdd_mul g.continuous.measurable.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  have hW : (∫z,|spatialGaussianLawWeight μ A g z|)≤‖g‖ := by
    have hh : (∫y,‖g y‖ ∂(μ:Measure (ℝ×ℝ)))≤‖g‖ := by
      exact (integral_mono (g.integrable (μ:=(μ:Measure (ℝ×ℝ)))).norm (integrable_const _)
        g.norm_coe_le_norm).trans_eq (by simp)
    simpa only [Real.norm_eq_abs] using hg.2.trans hh
  have hP : (∫z,|g z*spatialGaussianLawDensity μ A z|)≤‖g‖ := by
    calc
      _ ≤ ∫z,‖g‖*spatialGaussianLawDensity μ A z := by
        apply integral_mono hip.abs (hd.1.const_mul ‖g‖)
        intro z
        change |g z*spatialGaussianLawDensity μ A z|≤‖g‖*spatialGaussianLawDensity μ A z
        rw [abs_mul,abs_of_pos (spatialGaussianLawDensity_positive μ A hA z)]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm z)
          (spatialGaussianLawDensity_positive μ A hA z).le
      _ = _ := by rw [integral_const_mul,hd.2,mul_one]
  calc
    _ ≤ ∫z,(|spatialGaussianLawWeight μ A g z|+|g z*spatialGaussianLawDensity μ A z|) :=
      integral_mono (hg.1.sub hip).abs (hg.1.abs.add hip.abs) (fun _=>abs_sub _ _)
    _ = (∫z,|spatialGaussianLawWeight μ A g z|)+(∫z,|g z*spatialGaussianLawDensity μ A z|) :=
      integral_add hg.1.abs hip.abs
    _ ≤ _ := by linarith

end
end LSV
