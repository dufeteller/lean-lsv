import LSV.GaussianPriceMoments
import LSV.ScalarEulerPositiveGaussianDensity
import LSV.ContinuousDensityProbability

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A Gaussian upper envelope propagates precisely the available initial
exponential moment. It does not replace it by a higher-order moment. -/
theorem density_gaussianMixture_exp_bound
    (μ ν : ProbabilityMeasure ℝ) (p : ℝ→ℝ) (hp : Measurable p)
    (hp0 : ∀ y,0≤p y)
    (hν : volume.withDensity (fun y=>ENNReal.ofReal (p y))=(ν:Measure ℝ))
    (v B r : ℝ) (hv : 0<v) (hB : 0≤B)
    (hbound : ∀ y,p y≤B*(∫x,gaussianHeatKernel v (x-y) ∂(μ:Measure ℝ)))
    (hi : Integrable (fun x=>Real.exp (r*x)) (μ:Measure ℝ)) :
    Integrable (fun y=>Real.exp (r*y)) (ν:Measure ℝ) ∧
    (∫y,Real.exp (r*y) ∂(ν:Measure ℝ))≤
      B*Real.exp (v*r^2/2)*(∫x,Real.exp (r*x) ∂(μ:Measure ℝ)) := by
  obtain ⟨hgi,hge⟩:=gaussianInitialMixture_exp_integral μ v r hv hi
  have hpi : Integrable (fun y=>p y*Real.exp (r*y)) volume := by
    apply (hgi.const_mul B).mono' (hp.mul (by fun_prop)).aestronglyMeasurable
    exact ae_of_all _ (fun y=>by
      simp only [Pi.mul_apply]
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp0 y) (Real.exp_pos _).le)]
      nlinarith [mul_le_mul_of_nonneg_right (hbound y) (Real.exp_pos (r*y)).le])
  have hw:=integrable_withDensity_iff_integrable_smul₀'
    hp.aemeasurable.ennreal_ofReal (ae_of_all volume (fun _=>ENNReal.ofReal_lt_top))
    (g:=fun y=>Real.exp (r*y))
  have hνi : Integrable (fun y=>Real.exp (r*y)) (ν:Measure ℝ) := by
    rw [←hν]
    apply hw.mpr
    simpa only [ENNReal.toReal_ofReal (hp0 _),smul_eq_mul] using hpi
  refine ⟨hνi,?_⟩
  rw [←hν,integral_withDensity_ofReal volume p hp.aemeasurable (ae_of_all _ hp0)]
  have hb:=integral_mono_ae hpi (hgi.const_mul B) (ae_of_all _ (fun y=>by
    nlinarith [mul_le_mul_of_nonneg_right (hbound y) (Real.exp_pos (r*y)).le]))
  simpa only [integral_const_mul,hge,mul_assoc] using hb

/-- A uniform-in-time exponential moment for the actual scalar law curve.
The initial law remains arbitrary apart from the SAME requested moment. -/
theorem HasPositiveGaussianMixtureCurve.uniform_exp_moment
    {q : ℝ→ProbabilityMeasure ℝ} {a : ℝ×ℝ→ℝ} {T : ℝ}
    (H : HasPositiveGaussianMixtureCurve q a T) (hT : 0≤T) (r : ℝ)
    (hi₀ : Integrable (fun x=>Real.exp (r*x)) (q 0:Measure ℝ)) :
    ∃ C : ℝ,0≤C ∧ ∀ t∈Icc 0 T,
      Integrable (fun x=>Real.exp (r*x)) (q t:Measure ℝ) ∧
      (∫x,Real.exp (r*x) ∂(q t:Measure ℝ))≤C := by
  obtain ⟨hm,hpos,hrep,c,C,B,V,hc,hC,hB,hV,hbounds⟩:=H
  let E:=∫x,Real.exp (r*x) ∂(q 0:Measure ℝ)
  let C₀:=(1+B*Real.exp (V*T*r^2/2))*E
  have hE : 0≤E:=integral_nonneg (fun _=>(Real.exp_pos _).le)
  refine ⟨C₀,by dsimp [C₀]; positivity,?_⟩
  intro t ht
  by_cases hz:t=0
  · subst t
    refine ⟨hi₀,?_⟩
    change E≤C₀
    dsimp [C₀]
    nlinarith [mul_nonneg hB (Real.exp_pos (V*T*r^2/2)).le]
  have ht0 : 0<t:=lt_of_le_of_ne ht.1 (Ne.symm hz)
  have ht' : t∈Ioc 0 T:=⟨ht0,ht.2⟩
  obtain ⟨hi,hb⟩:=density_gaussianMixture_exp_bound (q 0) (q t)
    (fun y=>scalarParametrixInitialMixture a (q 0) (t,y))
    (hm.comp (measurable_const.prodMk measurable_id)) (fun y=>(hpos t ht' y).le)
    (hrep t ht').2.2.2 (V*t) B r (mul_pos hV ht0) hB
    (fun y=>(hbounds t ht' y).2) hi₀
  refine ⟨hi,hb.trans ?_⟩
  have he : Real.exp (V*t*r^2/2)≤Real.exp (V*T*r^2/2):=Real.exp_le_exp.mpr (by
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hV.le) (sq_nonneg r)
    linarith)
  have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hB) hE
  change B*Real.exp (V*t*r^2/2)*E≤C₀
  dsimp [C₀]
  linarith

end
end LSV
