import LSV.SpatialC2JetLocality
import LSV.SpatialAdjointBufferCutoff
import LSV.Classical.WholeSpaceGaussianAdjointCoefficients
import LSV.Classical.WholeSpaceGaussianLocalization

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

theorem spatialAdjointBufferCutoff_eventually_one (n : ℕ) (z : ℝ×ℝ)
    (hz : ‖z‖≤2*((n:ℝ)+1)) :
    spatialAdjointBufferCutoff n=ᶠ[𝓝 z](fun _=>1) := by
  have hzin : z∈Metric.ball 0 (3*((n:ℝ)+1)) := by
    simp only [Metric.mem_ball,dist_zero_right]
    have hn:=Nat.cast_nonneg (α:=ℝ) n
    linarith
  filter_upwards [Metric.isOpen_ball.mem_nhds hzin] with y hy
  have hyn : ‖y‖<3*((n:ℝ)+1) := by
    simpa only [Metric.mem_ball,dist_zero_right] using hy
  exact spatialAdjointBufferCutoff_one n y hyn.le

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The actual near-field initial density. The buffer cutoff is fixed
independently of the Euler mesh and leaves the killed ball unchanged. -/
def timeGaussianCutoffDensity (ε : ℝ) (n : ℕ) (r : ℝ) (z : ℝ×ℝ) : ℝ :=
  spatialAdjointBufferCutoff n z*C.timeGaussianDensity ε (r,z)

theorem timeGaussianCutoffDensity_contDiff_two (ε : ℝ) (hε : 0<ε)
    (n : ℕ) (r : ℝ) (hr : 0≤r) : ContDiff ℝ 2 (C.timeGaussianCutoffDensity ε n r) :=
  ((spatialAdjointBufferCutoff_smooth n).of_le (by simp)).mul
    (C.timeGaussianDensity_contDiff_two ε hε r hr)

theorem timeGaussianCutoffDensity_compact (ε : ℝ) (n : ℕ) (r : ℝ) :
    HasCompactSupport (C.timeGaussianCutoffDensity ε n r) :=
  (spatialAdjointBufferCutoff_compact n).mul_right

theorem timeGaussianCutoffDensity_nonnegative (ε : ℝ) (hε : 0<ε)
    (n : ℕ) (r : ℝ) (hr : 0≤r) (z : ℝ×ℝ) :
    0≤C.timeGaussianCutoffDensity ε n r z :=
  mul_nonneg (spatialAdjointBufferCutoff_bounds n z).1
    (C.timeGaussianDensity_positive ε hε (r,z) hr).le

theorem timeGaussianCutoffDensity_jet_integrable (ε : ℝ) (hε : 0<ε)
    (n : ℕ) (r : ℝ) (hr : 0≤r) (i : Fin 6) :
    Integrable (spatialTestJet (C.timeGaussianCutoffDensity ε n r) i) volume :=
  spatialTestJet_c2_integrable _ (C.timeGaussianCutoffDensity_contDiff_two ε hε n r hr)
    (C.timeGaussianCutoffDensity_compact ε n r) i

theorem timeGaussianCutoffDensity_jet_tsupport (ε : ℝ) (n : ℕ) (r : ℝ) (i : Fin 6) :
    tsupport (spatialTestJet (C.timeGaussianCutoffDensity ε n r) i)⊆
      Metric.closedBall 0 (4*((n:ℝ)+1)) :=
  (spatialTestJet_tsupport_subset _ i).trans
    (tsupport_mul_subset_left.trans (spatialAdjointBufferCutoff_tsupport n))

theorem timeGaussianCutoffDensity_eventuallyEq (ε : ℝ) (n : ℕ) (r : ℝ) (z : ℝ×ℝ)
    (hz : ‖z‖≤2*((n:ℝ)+1)) :
    C.timeGaussianCutoffDensity ε n r=ᶠ[𝓝 z](fun y=>C.timeGaussianDensity ε (r,y)) := by
  filter_upwards [spatialAdjointBufferCutoff_eventually_one n z hz] with y hy
  simp only [timeGaussianCutoffDensity,hy,one_mul]

theorem timeGaussianCutoffDensity_jet_eq (ε : ℝ) (n : ℕ) (r : ℝ) (z : ℝ×ℝ)
    (hz : ‖z‖≤2*((n:ℝ)+1)) (i : Fin 6) :
    spatialTestJet (C.timeGaussianCutoffDensity ε n r) i z=
      spatialTestJet (fun y=>C.timeGaussianDensity ε (r,y)) i z :=
  spatialTestJet_eq_of_eventuallyEq (C.timeGaussianCutoffDensity_eventuallyEq ε n r z hz) i

/-- A Borel representative of the genuine adjoint of the frozen cutoff
density. Coefficient time dependence remains merely measurable. -/
def timeGaussianCutoffSource (ε : ℝ) (n : ℕ) (r : ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  ∑i : Fin 6,C.timeGaussianAdjointJetCoefficients ε i w*
    spatialTestJet (C.timeGaussianCutoffDensity ε n r) i w.2

theorem timeGaussianCutoffSource_measurable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (r : ℝ) (hr : 0≤r) :
    Measurable (C.timeGaussianCutoffSource ε n r) := by
  apply Finset.measurable_sum
  intro i _
  exact (C.timeGaussianAdjointJetCoefficients_measurable H ε i).mul
    ((spatialTestJet_c2_continuous _
      (C.timeGaussianCutoffDensity_contDiff_two ε hε n r hr) i).measurable.comp measurable_snd)

/-- The source representative is an actual differentiated adjoint,
not a prescribed right-hand side. -/
theorem timeGaussianCutoffSource_eq_adjoint (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (r : ℝ) (hr : 0≤r) :
    ∀ᵐt∂compactTimeMeasure d.T,∀z,
      C.timeGaussianCutoffSource ε n r (t,z)=
        spatialAdjointDensity
          (fun i y=>C.timeGaussianDrift ε i (t,y))
          (fun i y=>C.timeGaussianCovariance ε i (t,y))
          (C.timeGaussianCutoffDensity ε n r) z := by
  filter_upwards [C.timeGaussianCoefficients_contDiff_two H ε hε,
    C.timeGaussianAdjointJetCoefficients_actual H ε hε] with t ht hj
  intro z
  rw [spatialAdjointDensity_eq_jet_sum _ _ _ ht.2 ht.1
    (C.timeGaussianCutoffDensity_contDiff_two ε hε n r hr)]
  exact Finset.sum_congr rfl (fun i _=>by rw [hj i z])

/-- On the killed ball, the true adjoint of the cutoff density at the
current time is exactly the original Gaussian strong source. -/
theorem timeGaussianCutoffSource_eq_strongSource (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∀ᵐt∂compactTimeMeasure d.T,∀z,‖z‖≤2*((n:ℝ)+1)→
      C.timeGaussianCutoffSource ε n t (t,z)=C.timeGaussianStrongSource ε (t,z) := by
  filter_upwards [C.timeGaussianStrongSource_eq_borel_adjoint_sum H ε hε,
    ae_restrict_mem measurableSet_Icc] with t ht hmem
  intro z hz
  rw [ht z]
  apply Finset.sum_congr rfl
  intro i _
  rw [C.timeGaussianCutoffDensity_jet_eq ε n t z hz i,
    C.timeGaussianDensityJet_actual ε hε t hmem.1 i]

/-- Spatial integrability of the actual differentiated cutoff source is
derived from C2 and compact support, without global coefficient bounds. -/
theorem timeGaussianCutoffSource_integrable_slices (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (r : ℝ) (hr : 0≤r) :
    ∀ᵐt∂compactTimeMeasure d.T,
      Integrable (fun z=>C.timeGaussianCutoffSource ε n r (t,z)) volume := by
  filter_upwards [C.timeGaussianCutoffSource_eq_adjoint H ε hε n r hr,
    C.timeGaussianCoefficients_contDiff_two H ε hε] with t he hc
  exact (spatialAdjointDensity_c2_integrable _ _ _ hc.2 hc.1
    (C.timeGaussianCutoffDensity_contDiff_two ε hε n r hr)
    (C.timeGaussianCutoffDensity_compact ε n r)).congr (ae_of_all _ (fun z=>(he z).symm))

/-- The compactly supported source has a genuine space-time L1 budget.
Its bound is derived from the original G0 factor moment. -/
theorem timeGaussianCutoffSource_integrable (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (r : ℝ) (hr : 0≤r) :
    Integrable (C.timeGaussianCutoffSource ε n r) ((compactTimeMeasure d.T).prod volume) := by
  let S:=Metric.closedBall (0 : ℝ×ℝ) (4*((n:ℝ)+1))
  have hS : IsCompact S:=isCompact_closedBall _ _
  obtain ⟨B,hB,hb⟩:=C.timeGaussianAdjointJetCoefficients_uniform_local_bound
    H hlampos hi₀ ε hε S hS
  let u : Fin 6→ℝ×ℝ→ℝ:=spatialTestJet (C.timeGaussianCutoffDensity ε n r)
  have hui (i : Fin 6) : Integrable (u i) volume:=C.timeGaussianCutoffDensity_jet_integrable ε hε n r hr i
  have he (t : ℝ) : (fun z=>C.timeGaussianCutoffSource ε n r (t,z))=
      fun z=>∑i : Fin 6,C.timeGaussianRestrictedAdjoint ε S i (t,z)*u i z := by
    funext z
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz:z∈S
    · simp only [timeGaussianRestrictedAdjoint,indicator_of_mem hz]
      rfl
    · have hzero : u i z=0:=image_eq_zero_of_notMem_tsupport
        (fun hh=>hz (C.timeGaussianCutoffDensity_jet_tsupport ε n r i hh))
      simp only [u] at hzero
      simp only [timeGaussianRestrictedAdjoint,
        indicator_of_notMem hz,hzero,mul_zero,zero_mul]
  have hslice : ∀ᵐt∂compactTimeMeasure d.T,
      (∫z,|C.timeGaussianCutoffSource ε n r (t,z)|)≤B*∑i : Fin 6,∫z,|u i z| := by
    filter_upwards [hb] with t ht
    simp_rw [congrFun (he t)]
    exact (finite_weighted_L1_bound volume _ u
      (fun i=>(C.timeGaussianRestrictedAdjoint_measurable H ε S hS.measurableSet i).comp
        (measurable_const.prodMk measurable_id)) hui B (fun i z=>by
          by_cases hz:z∈S
          · simpa only [Function.comp_def,id_eq,timeGaussianRestrictedAdjoint,indicator_of_mem hz] using ht i z hz
          · simpa only [Function.comp_def,id_eq,timeGaussianRestrictedAdjoint,indicator_of_notMem hz,abs_zero] using hB)).2
  have hm:=C.timeGaussianCutoffSource_measurable H ε hε n r hr
  have hti : Integrable (fun t=>∫z,‖C.timeGaussianCutoffSource ε n r (t,z)‖)
      (compactTimeMeasure d.T) := by
    apply (integrable_const (B*∑i : Fin 6,∫z,|u i z|)).mono'
      hm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    filter_upwards [hslice] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
    simpa only [Real.norm_eq_abs] using ht
  exact (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨C.timeGaussianCutoffSource_integrable_slices H ε hε n r hr,hti⟩

/-- On the killed ball, the time-freezing remainder of the actual cutoff
adjoint is precisely the already controlled Borel six-jet remainder. -/
theorem timeGaussianCutoffSource_freeze_identity (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (r : ℝ) (hr : 0≤r) :
    ∀ᵐt∂compactTimeMeasure d.T,∀z,‖z‖≤2*((n:ℝ)+1)→
      C.timeGaussianStrongSource ε (t,z)-C.timeGaussianCutoffSource ε n r (t,z)=
        C.timeGaussianJetFreeze ε
          (C.timeGaussianRestrictedAdjoint ε (Metric.closedBall 0 (2*((n:ℝ)+1)))) r (t,z) := by
  filter_upwards [C.timeGaussianStrongSource_eq_borel_adjoint_sum H ε hε] with t ht
  intro z hz
  have hzin : z∈Metric.closedBall 0 (2*((n:ℝ)+1)) := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  rw [ht z]
  unfold timeGaussianCutoffSource timeGaussianJetFreeze
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [C.timeGaussianCutoffDensity_jet_eq ε n r z hz i,
    C.timeGaussianDensityJet_actual ε hε r hr i]
  simp only [timeGaussianRestrictedAdjoint,indicator_of_mem hzin]
  ring

/-- The localized Euler field and the original regularized field give
the same adjoint on the full cutoff density, including on its boundary.
This follows from equality of the actual products before differentiation. -/
theorem timeGaussianCutoffDensity_localized_adjoint_eq (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (n : ℕ) (r t : ℝ) (ht : t∈Icc 0 d.T) (z : ℝ×ℝ) :
    spatialAdjointDensity
      (fun i y=>(C.localizedGaussianField H ε (4*n+3)).drift i (t,y))
      (fun i y=>(C.localizedGaussianField H ε (4*n+3)).covariance i (t,y))
      (C.timeGaussianCutoffDensity ε n r) z=
    spatialAdjointDensity
      (fun i y=>C.timeGaussianDrift ε i (t,y))
      (fun i y=>C.timeGaussianCovariance ε i (t,y))
      (C.timeGaussianCutoffDensity ε n r) z := by
  have hprod (y : ℝ×ℝ) :
      (∀i : Fin 2,(C.localizedGaussianField H ε (4*n+3)).drift i (t,y)*
        C.timeGaussianCutoffDensity ε n r y=
        C.timeGaussianDrift ε i (t,y)*C.timeGaussianCutoffDensity ε n r y) ∧
      (∀i : Fin 3,(C.localizedGaussianField H ε (4*n+3)).covariance i (t,y)*
        C.timeGaussianCutoffDensity ε n r y=
        C.timeGaussianCovariance ε i (t,y)*C.timeGaussianCutoffDensity ε n r y) := by
    by_cases hy:y∈tsupport (spatialAdjointBufferCutoff n)
    · have hball : y∈Metric.closedBall 0 (((4*n+3:ℕ):ℝ)+1) := by
        have he : ((4*n+3:ℕ):ℝ)+1=4*((n:ℝ)+1) := by push_cast; ring
        rw [he]
        exact spatialAdjointBufferCutoff_tsupport n hy
      have hh:=C.localizedGaussianField_eq_on_closedBall ε (4*n+3) t ht y hball
      exact ⟨fun i=>congrArg (·*C.timeGaussianCutoffDensity ε n r y) (hh.2 i),
        fun i=>congrArg (·*C.timeGaussianCutoffDensity ε n r y) (hh.1 i)⟩
    · have hp : C.timeGaussianCutoffDensity ε n r y=0 := by
        simp only [timeGaussianCutoffDensity,image_eq_zero_of_notMem_tsupport hy,zero_mul]
      simp only [hp,mul_zero,and_self,implies_true]
  have hb (i : Fin 2) := funext (fun y=>(hprod y).1 i)
  have ha (i : Fin 3) := funext (fun y=>(hprod y).2 i)
  simp only [spatialAdjointDensity,hb,ha]

theorem timeGaussianCutoffSource_eq_localized_adjoint (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (r : ℝ) (hr : 0≤r) :
    ∀ᵐt∂compactTimeMeasure d.T,∀z,
      C.timeGaussianCutoffSource ε n r (t,z)=
        spatialAdjointDensity
          (fun i y=>(C.localizedGaussianField H ε (4*n+3)).drift i (t,y))
          (fun i y=>(C.localizedGaussianField H ε (4*n+3)).covariance i (t,y))
          (C.timeGaussianCutoffDensity ε n r) z := by
  filter_upwards [C.timeGaussianCutoffSource_eq_adjoint H ε hε n r hr,
    ae_restrict_mem measurableSet_Icc] with t he ht
  intro z
  rw [C.timeGaussianCutoffDensity_localized_adjoint_eq H ε n r t ht z]
  exact he z

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
