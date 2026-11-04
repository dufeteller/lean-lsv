import LSV.ScalarResolventEnergyEvolution
import LSV.ScalarWholeLineResolventTemporal

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The analytic class already produced by the score-based construction:
actual probability densities at positive times, the proved heat envelope,
and the original integrated scalar PDE. No energy identity is included. -/
def HasScalarScoreDensityCurve (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  Continuous q ∧ ∃ p : ℝ × ℝ → ℝ, Measurable p ∧ (∀ z,0≤p z) ∧
  ∃ C : ℝ,0<C ∧
  (∀ t∈Ioc 0 T,volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ) ∧
    Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1 ∧
    (∀ᵐ x ∂volume,p (t,x)≤1+C*(1+(1/t)^((1:ℝ)/2)))) ∧
  (∀ f : ℝ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → ∀ t∈Icc 0 T,
    (∫ x,f x ∂(q t : Measure ℝ))=(∫ x,f x ∂(q 0 : Measure ℝ))+
      ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ))

/-- All temporal and L2 inputs to the energy theorem are derived from the
PDE and the score-derived density estimate. -/
theorem scalar_score_density_evolution
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a p : ℝ × ℝ → ℝ) (T A C : ℝ) (hT : 0≤T) (hA : 0≤A)
    (ha : Measurable a) (hp : Measurable p) (hp0 : ∀ z,0≤p z)
    (hb : ∀ t∈Icc 0 T,∀ x,|a (t,x)|≤A)
    (hslice : ∀ t∈Ioc 0 T,volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ) ∧
      Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1 ∧
      (∀ᵐ x ∂volume,p (t,x)≤1+C*(1+(1/t)^((1:ℝ)/2))))
    (heq : ∀ f : ℝ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → ∀ t∈Icc 0 T,
      (∫ x,f x ∂(q t : Measure ℝ))=(∫ x,f x ∂(q 0 : Measure ℝ))+
      ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ)) :
    MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume) ∧
      HasScalarDensityResolventEvolution q a p T := by
  have h2 := scalar_density_memLp_two p hp hp0 T C hT (fun t ht=>(hslice t ht).2)
  have hflux := scalar_density_flux_memLp_two p a T A h2 ha (fun t ht=>hb t ⟨ht.1.le,ht.2⟩)
  have he := scalar_resolvent_temporal_tests q hq a ha T A hT hA hb heq
  refine ⟨h2,?_⟩
  apply scalar_density_resolvent_evolution q a p T hT ha hp hp0 (fun t ht=>(hslice t ht).1) _ hflux he
  intro t ht
  have ham : AEStronglyMeasurable (fun x=>a (t,x)) volume :=
    (ha.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact (hslice t ht).2.1.bdd_mul ham
    (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hb t ⟨ht.1.le,ht.2⟩ x))

/-- Uniqueness from the original scalar PDE in the class already obtained
by compactness. In particular the temporal energy identity is proved,
not hidden in the solution class. -/
theorem scalar_score_density_curve_unique
    (q ν : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ) (T amin amax : ℝ)
    (hT : 0≤T) (hmin : 0≤amin) (ha : Measurable a)
    (hb : ∀ t∈Icc 0 T,∀ x,amin≤a (t,x) ∧ a (t,x)≤amax)
    (hqD : HasScalarScoreDensityCurve q a T) (hνD : HasScalarScoreDensityCurve ν a T)
    (hzero : q 0=ν 0) : ∀ t∈Icc 0 T,q t=ν t := by
  obtain ⟨hq,p,hp,hp0,Cp,hCp,hps,heq⟩ := hqD
  obtain ⟨hν,r,hr,hr0,Cr,hCr,hrs,heν⟩ := hνD
  have hA : 0≤amax := hmin.trans ((hb 0 ⟨le_rfl,hT⟩ 0).1.trans (hb 0 ⟨le_rfl,hT⟩ 0).2)
  have hab (t : ℝ) (ht : t∈Icc 0 T) (x : ℝ) : |a (t,x)|≤amax := by
    rw [abs_of_nonneg (hmin.trans (hb t ht x).1)]
    exact (hb t ht x).2
  have hpD := scalar_score_density_evolution q hq a p T amax Cp hT hA ha hp hp0 hab hps heq
  have hrD := scalar_score_density_evolution ν hν a r T amax Cr hT hA ha hr hr0 hab hrs heν
  apply scalar_resolvent_density_unique q ν hq hν a p r T amin amax hmin ha hp hr hp0 hr0 hb
    (fun t ht=>⟨(hps t ht).2.1,(hps t ht).2.2.1⟩)
    (fun t ht=>⟨(hrs t ht).2.1,(hrs t ht).2.2.1⟩)
    (fun t ht=>(hps t ht).1) (fun t ht=>(hrs t ht).1) hpD.1 hrD.1 _ hpD.2 hrD.2 hzero
  intro δ t hδ hδt htT
  let M := 1+max Cp Cr*(1+(1/δ)^((1:ℝ)/2))
  have hC : 0≤max Cp Cr := hCp.le.trans (le_max_left _ _)
  have hM : 0≤M := by dsimp [M]; positivity
  refine ⟨M,hM,?_,?_⟩
  all_goals
    intro s hs
    have hsT : s∈Ioc 0 T := ⟨hδ.trans_le hs.1,hs.2.trans htT⟩
    have hs0 : 0<s := hsT.1
    have hpow : (1/s)^((1:ℝ)/2)≤(1/δ)^((1:ℝ)/2) :=
      Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le hδ hs.1) (by norm_num)
  · filter_upwards [(hps s hsT).2.2.2] with x hx
    apply hx.trans
    change 1+Cp*(1+(1/s)^((1:ℝ)/2))≤1+max Cp Cr*(1+(1/δ)^((1:ℝ)/2))
    simpa only [add_comm] using add_le_add_left (mul_le_mul (le_max_left _ _) (add_le_add_left hpow 1) (by positivity) hC) 1
  · filter_upwards [(hrs s hsT).2.2.2] with x hx
    apply hx.trans
    change 1+Cr*(1+(1/s)^((1:ℝ)/2))≤1+max Cp Cr*(1+(1/δ)^((1:ℝ)/2))
    simpa only [add_comm] using add_le_add_left (mul_le_mul (le_max_right _ _) (add_le_add_left hpow 1) (by positivity) hC) 1

namespace OriginalLSVCoefficientValues
/-- Original coefficients and an arbitrary initial probability produce a
scalar limit unique within the already proved density class. The same
subsequence still converges uniformly in time against every bounded
continuous test. Identification with the scalar SDE remains separate. -/
theorem scalarCenteredLaw_exists_unique_density_curve
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ q : ℝ → ProbabilityMeasure ℝ,HasScalarScoreDensityCurve q d.a d.T ∧
      q 0=μ₀.map Prod.fst ∧
      (∀ ν : ℝ → ProbabilityMeasure ℝ,HasScalarScoreDensityCurve ν d.a d.T →
        ν 0=μ₀.map Prod.fst → ∀ t∈Icc 0 d.T,ν t=q t) ∧
      ∃ σ : ℕ → ℕ,StrictMono σ ∧
        ∀ f : ℝ →ᵇ ℝ,TendstoUniformly
          (fun n (t : Icc (0:ℝ) d.T)=>∫ x,f x ∂(d.scalarCenteredLaw hT (σ n) lam hlam μ₀ t t.property : Measure ℝ))
          (fun t=>∫ x,f x ∂(q t : Measure ℝ)) atTop := by
  obtain ⟨q,hq,hzero,p,hp,hp0,C,hC,hslice,hL2,hflux,hspatial,htests,hevol,σ,hσ,hlim,heq⟩ :=
    d.scalarCenteredLaw_exists_resolvent_temporal_curve hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
  have hqD : HasScalarScoreDensityCurve q d.a d.T := by
    refine ⟨hq,p,hp,hp0,C,hC,hslice,?_⟩
    intro f hf hk t ht
    simpa only [hzero] using heq f hf hk t ht
  refine ⟨q,hqD,hzero,?_,σ,hσ,hlim⟩
  intro ν hν hνzero
  exact scalar_score_density_curve_unique ν q d.a d.T d.amin d.amax hT.le d.amin_pos.le
    d.a_measurable d.a_bounds hν hqD (hνzero.trans hzero.symm)
end OriginalLSVCoefficientValues
end
end LSV
