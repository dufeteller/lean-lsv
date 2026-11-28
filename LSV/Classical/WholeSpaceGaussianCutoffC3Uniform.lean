import LSV.Classical.WholeSpaceGaussianCutoffC3
import LSV.SpatialGaussianLocalizedC3Bounds
import LSV.SpatialC3IteratedBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- A fixed smooth compact cutoff has uniform bounds for its six real
jets and their first derivatives. -/
theorem spatialAdjointBufferCutoff_uniform_jet_C1 (n : ℕ) :
    ∃A : ℝ,0≤A ∧ ∀i : Fin 6,∀z : ℝ×ℝ,
      SpatialC1BoundAt (spatialTestJet (spatialAdjointBufferCutoff n) i) z A := by
  have hs (i : Fin 6):=spatialTestJet_smooth _ (spatialAdjointBufferCutoff_smooth n) i
  have hc (i : Fin 6):=spatialTestJet_compact _ (spatialAdjointBufferCutoff_compact n) i
  have hv (i : Fin 6):=(hs i).continuous.bounded_above_of_compact_support (hc i)
  have hd (i : Fin 6):=
    (show ContDiff ℝ ∞ (fderiv ℝ (spatialTestJet (spatialAdjointBufferCutoff n) i)) from
      (hs i).fderiv_right (by simp)).continuous.bounded_above_of_compact_support ((hc i).fderiv ℝ)
  choose V hV using hv
  choose D hD using hd
  let A:=∑i : Fin 6,(|V i|+|D i|)
  have hA : 0≤A:=Finset.sum_nonneg (fun i _=>by positivity)
  have hh (i : Fin 6) : |V i|+|D i|≤A:=
    Finset.single_le_sum (f:=fun j : Fin 6=>|V j|+|D j|)
      (fun j _=>by positivity) (Finset.mem_univ i)
  refine ⟨A,hA,?_⟩
  intro i z
  exact ⟨(hs i).differentiable (by simp) z,
    (hV i z).trans ((le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hh i))),
    (hD i z).trans ((le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hh i)))⟩

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- All true Gaussian density jets and their first derivatives admit a
common bound over the closed time horizon. Only the probability mass is
used; no initial moment in either spatial coordinate is required. -/
theorem timeGaussianDensity_uniform_jet_C1 (ε : ℝ) (hε : 0<ε) :
    ∃B : ℝ,0≤B ∧ ∀r∈Icc (0:ℝ) d.T,∀i : Fin 6,∀z : ℝ×ℝ,
      SpatialC1BoundAt (spatialTestJet (fun y=>C.timeGaussianDensity ε (r,y)) i) z B := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianLawWeight_jet_uniform_C1_bound ε (ε*(1+d.T)) hε
  refine ⟨B,hB,?_⟩
  intro r hr i z
  have hA : ε*(1+r)∈Icc ε (ε*(1+d.T)):=⟨by nlinarith [hr.1],by nlinarith [hr.2]⟩
  have hh:=hb (C.law r) (ε*(1+r)) hA (fun _=>1) measurable_const (integrable_const 1) i z
  have hh' :
      ‖spatialTestJet (fun y=>C.timeGaussianDensity ε (r,y)) i z‖≤B ∧
      ‖fderiv ℝ (spatialTestJet (fun y=>C.timeGaussianDensity ε (r,y)) i) z‖≤B := by
    simpa only [timeGaussianDensity,gaussianDensity,spatialGaussianLawDensity,
      norm_one,integral_const,probReal_univ,smul_eq_mul,one_mul,mul_one] using hh
  exact ⟨(spatialTestJet_contDiff_one_of_contDiff_three _
    (C.timeGaussianDensity_contDiff_three ε hε r hr.1) i).differentiable (by norm_num) z,
    hh'.1,hh'.2⟩

theorem timeGaussianCutoffDensity_uniform_jet_C1 (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃B : ℝ,0≤B ∧ ∀r∈Icc (0:ℝ) d.T,∀i : Fin 6,∀z : ℝ×ℝ,
      SpatialC1BoundAt (spatialTestJet (C.timeGaussianCutoffDensity ε n r) i) z B := by
  obtain ⟨A,hA,hAjet⟩:=spatialAdjointBufferCutoff_uniform_jet_C1 n
  obtain ⟨B,hB,hBjet⟩:=C.timeGaussianDensity_uniform_jet_C1 ε hε
  refine ⟨8*A*B,by positivity,?_⟩
  intro r hr i z
  exact spatialTestJet_product_C1_bound _ _
    ((spatialAdjointBufferCutoff_smooth n).of_le (by simp))
    (C.timeGaussianDensity_contDiff_two ε hε r hr.1) z A B
    (fun j=>hAjet j z) (fun j=>hBjet r hr j z) i

/-- A genuine operator-norm bound for all iterated Fréchet derivatives
through order three, uniform in the frozen time and the spatial point. -/
theorem timeGaussianCutoffDensity_uniform_iteratedFDeriv_bound
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃B : ℝ,0≤B ∧ ∀r∈Icc (0:ℝ) d.T,∀m : ℕ,m≤3→∀z : ℝ×ℝ,
      ‖iteratedFDeriv ℝ m (C.timeGaussianCutoffDensity ε n r) z‖≤B := by
  obtain ⟨B,hB,hb⟩:=C.timeGaussianCutoffDensity_uniform_jet_C1 ε hε n
  refine ⟨4*B,by positivity,?_⟩
  intro r hr m hm z
  exact spatial_iteratedFDeriv_le_of_jet_C1 _
    (C.timeGaussianCutoffDensity_contDiff_three ε hε n r hr.1) z B
    (fun i=>hb r hr i z) m hm

/-- All these derivatives remain supported in the same fixed compact
set; no discontinuous zero extension is differentiated. -/
theorem timeGaussianCutoffDensity_iteratedFDeriv_tsupport
    (ε : ℝ) (n : ℕ) (r : ℝ) (m : ℕ) :
    tsupport (iteratedFDeriv ℝ m (C.timeGaussianCutoffDensity ε n r))⊆
      Metric.closedBall 0 (4*((n:ℝ)+1)) :=
  (tsupport_iteratedFDeriv_subset m).trans
    (tsupport_mul_subset_left.trans (spatialAdjointBufferCutoff_tsupport n))

/-- The actual third-derivative L1 norms needed by the Taylor remainder
are bounded before the frozen time or the Euler cell is chosen. -/
theorem timeGaussianCutoffDensity_uniform_iteratedFDeriv_L1
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃B : ℝ,0≤B ∧ ∀r∈Icc (0:ℝ) d.T,∀m : ℕ,m≤3→
      Integrable (iteratedFDeriv ℝ m (C.timeGaussianCutoffDensity ε n r)) volume ∧
      (∫z,‖iteratedFDeriv ℝ m (C.timeGaussianCutoffDensity ε n r) z‖)≤B := by
  obtain ⟨B,hB,hb⟩:=C.timeGaussianCutoffDensity_uniform_iteratedFDeriv_bound ε hε n
  let S:=Metric.closedBall (0 : ℝ×ℝ) (4*((n:ℝ)+1))
  have hS : IsCompact S:=isCompact_closedBall _ _
  letI : IsFiniteMeasure (volume.restrict S):=isFiniteMeasure_restrict.mpr (ne_of_lt hS.measure_lt_top)
  refine ⟨B*(volume S).toReal,by positivity,?_⟩
  intro r hr m hm
  have hi:=C.timeGaussianCutoffDensity_iteratedFDeriv_integrable ε hε n r hr.1 m hm
  refine ⟨hi,?_⟩
  have he : (∫z in S,‖iteratedFDeriv ℝ m (C.timeGaussianCutoffDensity ε n r) z‖)=
      ∫z,‖iteratedFDeriv ℝ m (C.timeGaussianCutoffDensity ε n r) z‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun hh=>hz
      (C.timeGaussianCutoffDensity_iteratedFDeriv_tsupport ε n r m hh)),norm_zero]
  have hbound:=integral_mono hi.norm.integrableOn
    (show Integrable (fun _ : ℝ×ℝ=>B) (volume.restrict S) from integrable_const B)
    (fun z=>hb r hr m hm z)
  rw [he] at hbound
  simpa only [integral_const,Measure.restrict_apply_univ,Measure.real,smul_eq_mul,mul_comm] using hbound

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
