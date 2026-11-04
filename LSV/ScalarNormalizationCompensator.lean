import LSV.ScalarNormalizedElementaryIntegrals

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

theorem bounded_primitive_increment (f : ℝ → ℝ) (hf : Measurable f)
    (A : ℝ) (hb : ∀ r, |f r|≤A) (s t : ℝ) (hs : 0≤s) (hst : s≤t) :
    (∫ r in Ioc 0 t, f r)-(∫ r in Ioc 0 s, f r)=∫ r in Ioc s t, f r := by
  have hi (v : ℝ) (hv : 0≤v) : IntervalIntegrable f volume 0 v := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mpr
    apply Integrable.mono' (integrable_const A) hf.aestronglyMeasurable
    exact ae_of_all _ hb
  rw [← intervalIntegral.integral_of_le (hs.trans hst),
    ← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_interval_sub_left (hi t (hs.trans hst)) (hi s hs),
    intervalIntegral.integral_of_le hst]

namespace OriginalLSVCoefficientValues

theorem scalarPathBracket_increment (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (s t : Icc (0:ℝ) d.T) (hst : s≤t) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarPathBracket hT t z-d.scalarPathBracket hT s z=
      ∫ r in Ioc s.1 t.1, extendedFactorDiffusion d.T d.amin d.a
        (r,z (scalarTimeClamp d.T hT r)) := by
  have hm : Measurable (fun r => extendedFactorDiffusion d.T d.amin d.a
      (r,z (scalarTimeClamp d.T hT r))) :=
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable).comp
      (measurable_id.prodMk (by fun_prop))
  have hb (r : ℝ) : |extendedFactorDiffusion d.T d.amin d.a
      (r,z (scalarTimeClamp d.T hT r))|≤d.amax := by
    have h := local_variance_time_extension_bounds d.T d.amin d.amax
      d.amin_le_amax d.a d.a_bounds (r,z (scalarTimeClamp d.T hT r))
    rw [abs_of_nonneg (d.amin_pos.le.trans h.1)]
    exact h.2
  simpa only [scalarPathBracket,scalarPathAction,mul_one,← mul_assoc,
    show (2:ℝ)*(1/2)=1 by norm_num,one_mul] using
    bounded_primitive_increment _ hm d.amax hb s t s.2.1 hst

/-- A cell's normalized compensator differs from its length only through
spatial variation along the path. No continuity in time of a is used. -/
theorem scalarNormalizationStep_compensator_error
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (τ : ℕ → Icc (0:ℝ) d.T) (hτ : Monotone τ) (k : ℕ)
    (z : C(Icc (0:ℝ) d.T,ℝ)) (δ : ℝ) (hδ : 0≤δ)
    (hz : ∀ r : Icc (0:ℝ) d.T, τ k≤r → r≤τ (k+1) → |z r-z (τ k)|≤δ) :
    |(d.scalarNormalizationStep τ k z)^2*
      (d.scalarPathBracket hT (τ (k+1)) z-d.scalarPathBracket hT (τ k) z)-
      ((τ (k+1)).1-(τ k).1)|≤
        ((L:ℝ)/d.amin)*δ*((τ (k+1)).1-(τ k).1) := by
  have hst : (τ k).1≤(τ (k+1)).1 := hτ (Nat.le_succ k)
  by_cases hh : 0<(τ (k+1)).1-(τ k).1
  · let a := extendedFactorDiffusion d.T d.amin d.a
    let V := d.scalarEulerVariance (τ k).1 ((τ (k+1)).1-(τ k).1) (z (τ k))
    have hV : d.amin≤V := (d.scalarEulerVariance_bounds _ _ hh _).1
    have hVp : 0<V := d.amin_pos.trans_le hV
    have ha : Measurable a := extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable
    have hab (r x : ℝ) : |a (r,x)|≤d.amax := by
      have h := local_variance_time_extension_bounds d.T d.amin d.amax
        d.amin_le_amax d.a d.a_bounds (r,x)
      rw [abs_of_nonneg (d.amin_pos.le.trans h.1)]
      exact h.2
    have hi (f : ℝ → ℝ) (hf : Measurable f) :
        IntegrableOn (fun r => a (r,f r)) (Ioc (τ k).1 (τ (k+1)).1) := by
      apply Integrable.mono' (integrable_const d.amax)
        ((ha.comp (measurable_id.prodMk hf)).aestronglyMeasurable)
      exact ae_of_all _ (fun r => hab r (f r))
    have he : |(∫ r in Ioc (τ k).1 (τ (k+1)).1,
        a (r,z (scalarTimeClamp d.T hT r)))-
        (∫ r in Ioc (τ k).1 (τ (k+1)).1,a (r,z (τ k)))|
        ≤(L:ℝ)*δ*((τ (k+1)).1-(τ k).1) := by
      rw [← integral_sub (hi _ (by fun_prop)) (hi _ measurable_const),← Real.norm_eq_abs]
      have hn : ∀ᵐ r ∂volume.restrict (Ioc (τ k).1 (τ (k+1)).1),
          ‖a (r,z (scalarTimeClamp d.T hT r))-a (r,z (τ k))‖≤(L:ℝ)*δ := by
        filter_upwards [ae_restrict_of_ae hL,ae_restrict_mem measurableSet_Ioc] with r hr hs
        have hrT : r∈Icc 0 d.T := ⟨(τ k).2.1.trans hs.1.le,hs.2.trans (τ (k+1)).2.2⟩
        have hv := scalarTimeClamp_value d.T hT r hrT
        have hz' := hz (scalarTimeClamp d.T hT r) (by change (τ k).1≤_; rw [hv]; exact hs.1.le)
          (by change _≤(τ (k+1)).1; rw [hv]; exact hs.2)
        have hl : ‖a (r,z (scalarTimeClamp d.T hT r))-a (r,z (τ k))‖≤
            (L:ℝ)*|z (scalarTimeClamp d.T hT r)-z (τ k)| := by
          simpa only [Real.dist_eq,Real.norm_eq_abs] using
            hr.dist_le_mul (z (scalarTimeClamp d.T hT r)) (z (τ k))
        exact hl.trans (mul_le_mul_of_nonneg_left hz' L.coe_nonneg)
      simpa only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] using norm_integral_le_of_norm_le_const hn
    have havg : ((τ (k+1)).1-(τ k).1)*V=
        ∫ r in Ioc (τ k).1 (τ (k+1)).1,a (r,z (τ k)) := by
      simpa only [V,scalarEulerVariance,a,add_sub_cancel] using scalarTimeAverage_mul a (τ k).1
        ((τ (k+1)).1-(τ k).1) (z (τ k)) hh.ne'
    have hnorm : (d.scalarNormalizationStep τ k z)^2=V⁻¹ := by
      dsimp [scalarNormalizationStep]
      rw [ite_eq_left hh,inv_pow,Real.sq_sqrt hVp.le]
    rw [← havg] at he
    rw [hnorm,d.scalarPathBracket_increment hT _ _ (hτ (Nat.le_succ k))]
    have halg (b : ℝ) : V⁻¹*b-((τ (k+1)).1-(τ k).1)=
        V⁻¹*(b-((τ (k+1)).1-(τ k).1)*V) := by
      field_simp [hVp.ne']
    rw [halg,abs_mul,abs_of_pos (inv_pos.mpr hVp)]
    calc V⁻¹*|_|
        ≤V⁻¹*((L:ℝ)*δ*((τ (k+1)).1-(τ k).1)) := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hVp.le)
      _ ≤d.amin⁻¹*((L:ℝ)*δ*((τ (k+1)).1-(τ k).1)) := by
        exact mul_le_mul_of_nonneg_right (inv_anti₀ d.amin_pos hV)
          (mul_nonneg (mul_nonneg L.coe_nonneg hδ) hh.le)
      _ = _ := by ring
  · have hzero : (τ (k+1)).1=(τ k).1 := by linarith
    have htime : τ (k+1)=τ k := Subtype.ext hzero
    simp [htime]

theorem scalarNormalizationCompensator_terminal
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (τ : ℕ → Icc (0:ℝ) d.T) (hτ : Monotone τ) (N : ℕ)
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    elementaryIntegralCompensator (d.scalarPathBracket hT) τ (d.scalarNormalizationStep τ) N (τ N) z=
      ∑ k∈Finset.range N,(d.scalarNormalizationStep τ k z)^2*
        (d.scalarPathBracket hT (τ (k+1)) z-d.scalarPathBracket hT (τ k) z) := by
  unfold elementaryIntegralCompensator
  apply Finset.sum_congr rfl
  intro k hk
  rw [min_eq_right (hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hk))),
    min_eq_right (hτ (Finset.mem_range.mp hk).le)]

theorem scalarNormalizationCompensator_error
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (τ : ℕ → Icc (0:ℝ) d.T) (hτ : Monotone τ) (N : ℕ)
    (z : C(Icc (0:ℝ) d.T,ℝ)) (δ : ℝ) (hδ : 0≤δ)
    (hz : ∀ k<N, ∀ r : Icc (0:ℝ) d.T, τ k≤r → r≤τ (k+1) → |z r-z (τ k)|≤δ) :
    |elementaryIntegralCompensator (d.scalarPathBracket hT) τ (d.scalarNormalizationStep τ) N (τ N) z-
      ((τ N).1-(τ 0).1)|≤((L:ℝ)/d.amin)*δ*d.T := by
  rw [d.scalarNormalizationCompensator_terminal hT τ hτ N z,
    ← Finset.sum_range_sub (fun k => (τ k).1),← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc (∑ k∈Finset.range N,|_ - _|)
      ≤∑ k∈Finset.range N,((L:ℝ)/d.amin)*δ*((τ (k+1)).1-(τ k).1) := by
        apply Finset.sum_le_sum
        intro k hk
        exact d.scalarNormalizationStep_compensator_error hT L hL τ hτ k z δ hδ
          (hz k (Finset.mem_range.mp hk))
    _ = ((L:ℝ)/d.amin)*δ*((τ N).1-(τ 0).1) := by
      rw [← Finset.mul_sum,Finset.sum_range_sub (fun k => (τ k).1)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(τ N).2.2,(τ 0).2.1])
      (mul_nonneg (div_nonneg L.coe_nonneg d.amin_pos.le) hδ)

/-- On every continuous path, normalized elementary compensators converge
to elapsed time along deterministic partitions of vanishing mesh. The
only regularity of a used here is the a.e.-time spatial Lipschitz bound. -/
theorem scalarNormalizationCompensator_error_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (τ : ℕ → ℕ → Icc (0:ℝ) d.T) (hτ : ∀ n, Monotone (τ n)) (N : ℕ → ℕ)
    (mesh : ℕ → ℝ) (hmesh0 : Tendsto mesh atTop (𝓝 0))
    (hstep : ∀ n, ∀ k<N n,(τ n (k+1)).1-(τ n k).1≤mesh n)
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    Tendsto (fun n => elementaryIntegralCompensator (d.scalarPathBracket hT) (τ n)
      (d.scalarNormalizationStep (τ n)) (N n) (τ n (N n)) z-
      ((τ n (N n)).1-(τ n 0).1)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := ((L:ℝ)/d.amin)*d.T
  have hC : 0≤C := mul_nonneg (div_nonneg L.coe_nonneg d.amin_pos.le) hT
  let δ := ε/(C+1)
  have hδ : 0<δ := div_pos hε (by linarith)
  have hscale : δ*(C+1)=ε := div_mul_cancel₀ ε (by linarith : C+1≠0)
  obtain ⟨η,hη,huniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous z.continuous) δ hδ
  have he := (tendsto_order.mp hmesh0).2 η hη
  filter_upwards [he] with n hn
  have hb := d.scalarNormalizationCompensator_error hT L hL (τ n) (hτ n) (N n) z δ hδ.le
    (fun k hk r hr hr' => by
      apply le_of_lt
      have hd : dist r (τ n k)<η := by
        change |r.1-(τ n k).1|<η
        rw [abs_of_nonneg (sub_nonneg.mpr (show (τ n k).1≤r.1 from hr))]
        exact (sub_le_sub_right (show r.1≤(τ n (k+1)).1 from hr') _).trans_lt
          ((hstep n k hk).trans_lt hn)
      exact huniform hd)
  rw [Real.dist_eq,sub_zero]
  apply hb.trans_lt
  change ((L:ℝ)/d.amin)*δ*d.T<ε
  have heq : ((L:ℝ)/d.amin)*δ*d.T=δ*C := by dsimp [C]; ring
  rw [heq]
  nlinarith

/-- A uniform bound, independent of the partition and of the path. -/
theorem scalarNormalizationCompensator_bounds
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (τ : ℕ → Icc (0:ℝ) d.T) (hτ : Monotone τ) (N : ℕ)
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    0≤elementaryIntegralCompensator (d.scalarPathBracket hT) τ (d.scalarNormalizationStep τ) N (τ N) z ∧
    elementaryIntegralCompensator (d.scalarPathBracket hT) τ (d.scalarNormalizationStep τ) N (τ N) z≤
      d.amax/d.amin*d.T := by
  rw [d.scalarNormalizationCompensator_terminal hT τ hτ N z]
  have hnon (k : ℕ) : 0≤d.scalarPathBracket hT (τ (k+1)) z-d.scalarPathBracket hT (τ k) z :=
    sub_nonneg.mpr (d.scalarPathBracket_monotone hT z (hτ (Nat.le_succ k)))
  constructor
  · exact Finset.sum_nonneg (fun k _ => mul_nonneg (sq_nonneg _) (hnon k))
  · calc (∑ k∈Finset.range N,_)
        ≤∑ k∈Finset.range N,d.amin⁻¹*(d.amax*((τ (k+1)).1-(τ k).1)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hsq : (d.scalarNormalizationStep τ k z)^2≤d.amin⁻¹ := by
            have h := pow_le_pow_left₀ (abs_nonneg _) (d.scalarNormalizationStep_bound τ k z) 2
            simpa only [sq_abs,inv_pow,Real.sq_sqrt d.amin_pos.le] using h
          have hA := d.scalarPathBracket_time_bound hT (τ k) (τ (k+1)) z
          rw [abs_of_nonneg (hnon k),abs_of_nonneg
            (sub_nonneg.mpr (show (τ k).1≤(τ (k+1)).1 from hτ (Nat.le_succ k)))] at hA
          exact mul_le_mul hsq hA (hnon k) (inv_nonneg.mpr d.amin_pos.le)
      _ = (d.amax/d.amin)*((τ N).1-(τ 0).1) := by
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum,Finset.sum_range_sub (fun k => (τ k).1)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(τ N).2.2,(τ 0).2.1])
        (div_nonneg (d.amin_pos.le.trans d.amin_le_amax) d.amin_pos.le)

/-- The compensator convergence is instantiated from H1, rather than an
extra Lipschitz premise. It holds pathwise and in L1 under any probability
on continuous paths, in particular the actual Euler limit law. -/
theorem original_scalar_normalization_compensator_convergence
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (τ : ℕ → ℕ → Icc (0:ℝ) d.T) (hτ : ∀ n, Monotone (τ n)) (N : ℕ → ℕ)
    (mesh : ℕ → ℝ) (hmesh0 : Tendsto mesh atTop (𝓝 0))
    (hstep : ∀ n, ∀ k<N n,(τ n (k+1)).1-(τ n k).1≤mesh n) :
    let E := fun n z => elementaryIntegralCompensator (d.scalarPathBracket hT) (τ n)
      (d.scalarNormalizationStep (τ n)) (N n) (τ n (N n)) z-
      ((τ n (N n)).1-(τ n 0).1)
    (∀ z, Tendsto (fun n => E n z) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∫ z, |E n z| ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop (𝓝 0) := by
  dsimp only
  let E := fun n z => elementaryIntegralCompensator (d.scalarPathBracket hT) (τ n)
    (d.scalarNormalizationStep (τ n)) (N n) (τ n (N n)) z-
    ((τ n (N n)).1-(τ n 0).1)
  obtain ⟨L,hL⟩ := d.original_scalar_extended_lipschitz D DD K hK hD hDD hb hsec hc
  have ht (z : C(Icc (0:ℝ) d.T,ℝ)) : Tendsto (fun n => E n z) atTop (𝓝 0) :=
    d.scalarNormalizationCompensator_error_tendsto hT L hL τ hτ N mesh hmesh0 hstep z
  refine ⟨ht,?_⟩
  have hm (n : ℕ) : Measurable (E n) := by
    have hA (t : Icc (0:ℝ) d.T) :=
      (d.scalarPathBracket_continuous hT D DD K hK hD hDD hb hsec hc t).measurable
    have hH (k : ℕ) := ((d.scalarNormalizationStep_adapted (τ n) k).mono
      ((scalarNaturalPathFiltration d.T).le _)).measurable
    dsimp [E,elementaryIntegralCompensator]
    exact (Finset.measurable_sum _ (fun k _ => ((hH k).pow_const 2).mul ((hA _).sub (hA _)))).sub measurable_const
  have hbound (n : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) : |E n z|≤d.amax/d.amin*d.T+d.T := by
    have h := d.scalarNormalizationCompensator_bounds hT (τ n) (hτ n) (N n) z
    have hlen : 0≤(τ n (N n)).1-(τ n 0).1 := sub_nonneg.mpr (hτ n (Nat.zero_le _))
    have hlen' : (τ n (N n)).1-(τ n 0).1≤d.T := by linarith [(τ n (N n)).2.2,(τ n 0).2.1]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h.1,abs_of_nonneg hlen]; exact add_le_add h.2 hlen')
  have h := tendsto_integral_of_dominated_convergence
    (F:=fun n z => |E n z|) (f:=fun _ => (0:ℝ))
    (μ:=(P:Measure C(Icc (0:ℝ) d.T,ℝ))) (fun _ => d.amax/d.amin*d.T+d.T)
    (fun n => by simpa only [Real.norm_eq_abs] using (hm n).norm.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_abs] using hbound n z))
    (ae_of_all _ (fun z => by simpa only [abs_zero] using (ht z).abs))
  simpa only [integral_zero] using h

end OriginalLSVCoefficientValues
end
end LSV
