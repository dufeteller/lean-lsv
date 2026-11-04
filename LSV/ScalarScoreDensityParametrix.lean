import LSV.ScalarFrozenDensityDuhamel
import LSV.ScalarFrozenWeakDuhamel
import LSV.ScalarScoreDensityPointwiseEnvelope

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- The density form of Duhamel is derived from the original weak
Fokker--Planck equation; it is not supplied as a representation hypothesis. -/
theorem scalar_density_duhamel_from_fokkerPlanck
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a p : ℝ × ℝ → ℝ) (ha : Measurable a) (hp : Measurable p) (hp0 : ∀z,0≤p z)
    (t x lo hi : ℝ) (ht : 0<t) (hlo : 0<lo)
    (hb : ∀s∈Icc 0 t,∀z,lo≤a (s,z) ∧ a (s,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun z=>a (s,z)))
    (hden : ∀s∈Ioc 0 t,volume.withDensity (fun z=>ENNReal.ofReal (p (s,z)))=(q s:Measure ℝ))
    (hpi : Integrable (fun y=>p (t,y))) (hq0 : (q 0:Measure ℝ)=Measure.dirac x)
    (heq : ∀φ : ℝ → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀u∈Icc 0 t,
      (∫z,φ z ∂(q u:Measure ℝ))=(∫z,φ z ∂(q 0:Measure ℝ))+
        ∫s in 0..u,∫z,a (s,z)/2*(deriv (deriv φ) z-deriv φ z) ∂(q s:Measure ℝ)) :
    ∀ᵐ y,p (t,y)=scalarTerminalFrozenGaussian a 0 t x y+
      signedVolterraAction p (scalarFrozenSignedDefect a) (t,y) :=
  scalar_density_duhamel_from_weak_identity q hq a p ha hp hp0 t x lo hi ht hlo hb K hK hden hpi hq0
    (fun φ hφ hk=>scalar_curve_weak_duhamel_compact q hq a ha t lo hi ht hlo hb K hK heq φ hφ hk)

/-- The concrete signed parametrix represents every positive-time law,
and therefore has mass one and is nonnegative almost everywhere. These
facts are conclusions obtained from the true curve, not assumptions about
the signed series. Strict pointwise positivity is a separate statement. -/
def HasScalarParametrixDensityCurve (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ)
    (T x : ℝ) : Prop :=
  ∀t∈Ioc 0 T,
    Integrable (fun y=>scalarSignedParametrix a ((0,t),(x,y))) ∧
    (∀ᵐ y,0≤scalarSignedParametrix a ((0,t),(x,y))) ∧
    (∫y,scalarSignedParametrix a ((0,t),(x,y)))=1 ∧
    volume.withDensity (fun y=>ENNReal.ofReal (scalarSignedParametrix a ((0,t),(x,y))))=(q t:Measure ℝ)

/-- Closing the Dirac-initial identification: original scalar equation,
constructed scalar score density, actual frozen-kernel Duhamel identity,
then vanishing iterated remainder. No density bound, weak Duhamel identity,
parametrix convergence, mass or positivity is added to the hypotheses. -/
theorem HasScalarScoreDensityCurve.signedParametrix
    {q : ℝ → ProbabilityMeasure ℝ} {a : ℝ × ℝ → ℝ} {T : ℝ}
    (hcurve : HasScalarScoreDensityCurve q a T) (ha : Measurable a)
    (lo hi : ℝ) (hlo : 0<lo)
    (hb : ∀s∈Icc 0 T,∀z,lo≤a (s,z) ∧ a (s,z)≤hi)
    (K : ℝ≥0) (hK : ∀s∈Icc 0 T,LipschitzWith K (fun z=>a (s,z)))
    (x : ℝ) (hq0 : (q 0:Measure ℝ)=Measure.dirac x) :
    HasScalarParametrixDensityCurve q a T x := by
  obtain ⟨p,D,hD,hp,hp0,hpout,hps,hpb⟩ := scalar_score_density_exists_pointwise_envelope q a T hcurve
  obtain ⟨hq,pold,hpold,hpold0,Cold,hCold,hpsold,heq⟩ := hcurve
  have hduh : ∀t∈Ioc 0 T,∀ᵐ y,p (t,y)=scalarFrozenSignedKernel a ((0,t),(x,y))+
      signedVolterraAction p (scalarFrozenSignedDefect a) (t,y) := by
    intro t ht
    have hKt : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun z=>a (s,z)) :=
      (ae_restrict_mem measurableSet_Icc).mono (fun s hs=>hK s ⟨hs.1,hs.2.trans ht.2⟩)
    exact scalar_density_duhamel_from_fokkerPlanck q hq a p ha hp hp0 t x lo hi ht.1 hlo
      (fun s hs z=>hb s ⟨hs.1,hs.2.trans ht.2⟩ z) K hKt
      (fun s hs=>(hps s ⟨hs.1,hs.2.trans ht.2⟩).1) (hps t ht).2.1 hq0
      (fun φ hφ hk u hu=>heq φ hφ hk u ⟨hu.1,hu.2.trans ht.2⟩)
  intro t ht
  have hhi : 0<hi := hlo.trans_le ((hb 0 ⟨le_rfl,ht.1.le.trans ht.2⟩ x).1.trans
    (hb 0 ⟨le_rfl,ht.1.le.trans ht.2⟩ x).2)
  have hid := signedVolterra_solution_eq_Picard_ae p (scalarFrozenSignedKernel a) (scalarFrozenSignedDefect a)
    hp (scalarTerminalDefect_joint_measurable a ha) T (4*hi) D (scalarFrozenDefectBudget lo hi T K) x
    (by positivity) hD.le (scalarFrozenDefectBudget_nonneg lo hi T K) hpb
    (scalarFrozenSignedDefect_gaussian_bound a ha lo hi T hlo hb K hK) hduh t ht.1 ht.2
  change (fun y=>p (t,y))=ᵐ[volume](fun y=>scalarSignedParametrix a ((0,t),(x,y))) at hid
  refine ⟨(hps t ht).2.1.congr hid,?_,?_,?_⟩
  · filter_upwards [hid] with y hy
    rw [← hy]
    exact hp0 (t,y)
  · exact (integral_congr_ae hid).symm.trans (hps t ht).2.2
  · exact (withDensity_congr_ae (hid.fun_comp ENNReal.ofReal)).symm.trans (hps t ht).1

end
end LSV
