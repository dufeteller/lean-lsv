import LSV.Classical.WholeSpaceGaussianOccupationContraction
import LSV.Classical.WholeSpaceGaussianLocalization
import LSV.StoppedDriftResidual
import LSV.TightnessUniformApproximation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The stopped drifts are constructed from the localized coefficients.
Their laws are tight using the original occupation clipping budget; the
bound of an individual localized coefficient need not be uniform in m. -/
theorem localizedGaussian_exists_tight_stopped_drifts
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℕ→ℝ) (hε : ∀m,0<ε m) (n : ℕ→ℕ)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hd : ∀m,∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T (P m) (2*((n m:ℝ)+1)) s≤
      (C.timeGaussianLaw (ε m) s.1:Measure (ℝ×ℝ))) (i : Fin 2) :
    ∃ X : ℕ→C(Icc (0:ℝ) d.T,ℝ×ℝ)→C(Icc (0:ℝ) d.T,ℝ),
      (∀m,Measurable (X m)) ∧
      (∀m u t,X m u t=planarPathCoefficientIntegral
        ((C.localizedGaussianField H (ε m) (4*n m+3)).drift i) d.T hT.le
        (min t (planarPathExit d.T hT.le (2*((n m:ℝ)+1)) u)) u) ∧
      IsTightMeasureSet (range (fun m=>(P m:Measure _).map (X m))) := by
  let R := fun m=>2*((n m:ℝ)+1)
  let F := fun m=>(C.localizedGaussianField H (ε m) (4*n m+3)).drift i
  have hF (m) : Measurable (F m) := (C.localizedGaussianField H (ε m) (4*n m+3)).drift_measurable i
  have hb (m) : ∃B:ℝ,0≤B ∧ ∀ᵐs∂volume,∀z,‖F m (s,z)‖≤B := by
    obtain ⟨B,hB,L,hL⟩ := C.localizedGaussianField_uniform_global_budget H hlampos hi₀
      (ε m) (hε m) (4*n m+3)
    exact ⟨B,hB,hL.mono (fun s hs=>(hs.1 i).1)⟩
  choose B hB hbound using hb
  let X := fun m=>boundedStoppedDriftPath d.T hT.le (R m) (F m) (hF m) (B m) (hB m) (hbound m)
  have hXm (m) : Measurable (X m) := boundedStoppedDriftPath_measurable _ _ _ _ _ _ _ _
  refine ⟨X,hXm,fun _ _ _=>rfl,?_⟩
  let j : Fin 4 := if i=0 then 0 else 3
  let a : ℝ := if i=0 then -(1/2) else 1
  have ha : |a|≤1 := by dsimp [a]; split_ifs <;> norm_num
  let f := C.generatorCoefficientVector j
  have hf : Measurable f := C.generatorCoefficientVector_measurable H j
  have hfi := C.generatorCoefficientVector_integrable_occupation H j
  have hscale (e:ℝ) : C.timeGaussianDrift e i=(fun w=>a*C.timeGaussianCoefficient e f w) := by
    fin_cases i <;> simp [a,f,j,timeGaussianDrift,generatorCoefficientVector,div_eq_mul_inv,mul_comm]
  apply isTight_of_uniform_approximation_in_probability P X hXm
  intro r δ hr hδ
  obtain ⟨K,hK⟩ := C.timeGaussianKilledOccupation_uniform_clip_probability f hf hfi r δ hr hδ
  let A := fun m=>C.timeGaussianCoefficient (ε m) f
  have hAm (m) : Measurable (A m) := C.timeGaussianCoefficient_measurable (ε m) f hf
  let G := fun m w=>a*clip (K:ℝ) (A m w)
  have hGm (m) : Measurable (G m) := measurable_const.mul ((continuous_clip (K:ℝ)).measurable.comp (hAm m))
  have hGb (m) : ∀w,|G m w|≤(K:ℝ) := by
    intro w
    change |a*clip (K:ℝ) (A m w)|≤_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans
      (by simpa using clip_abs_le (K:ℝ) (A m w) (Nat.cast_nonneg K))
  have hGbound (m) : ∀ᵐs∂volume,∀z,‖G m (s,z)‖≤(K:ℝ) :=
    ae_of_all _ (fun s z=>by simpa only [Real.norm_eq_abs] using hGb m (s,z))
  let Y := fun m=>boundedStoppedDriftPath d.T hT.le (R m) (G m) (hGm m)
    (K:ℝ) (Nat.cast_nonneg K) (hGbound m)
  refine ⟨Y,fun m=>boundedStoppedDriftPath_measurable _ _ _ _ _ _ _ _,
    bounded_stopped_drift_laws_isTight d.T hT P R G hGm (K:ℝ) (Nat.cast_nonneg K) hGbound,?_⟩
  intro m
  let E := fun w=>|A m w-clip (K:ℝ) (A m w)|
  have hEm : Measurable E := continuous_abs.measurable.comp
    ((hAm m).sub ((continuous_clip (K:ℝ)).measurable.comp (hAm m)))
  let μ := planarKilledOccupation d.T hT.le (P m) (R m) ⟨d.T,hT.le,le_rfl⟩
  have hEi : Integrable E μ := (C.timeGaussianKilledOccupation_clip_error (ε m) (hε m)
    (P m) (R m) (hd m) ⟨d.T,hT.le,le_rfl⟩ f hf hfi (K:ℝ) (Nat.cast_nonneg K)).1
  have hAi : Integrable (A m) μ := (C.timeGaussianAverages_integrable_occupation H
    (ε m) (hε m) j).mono_measure (C.timeGaussianKilledOccupation_le (ε m) (P m) (R m) (hd m) _)
  have hGi : Integrable (G m) μ := (integrable_const (K:ℝ)).mono' (hGm m).aestronglyMeasurable
    (ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using hGb m w))
  have hdist := stopped_primitive_dist_le d.T hT.le (P m) (R m)
    (fun w=>a*A m w) (G m) E (measurable_const.mul (hAm m)) (hGm m) hEm
    (hAi.const_mul a) hGi hEi (fun _=>abs_nonneg _) (fun w=>by
      change |a*A m w-a*clip (K:ℝ) (A m w)|≤|A m w-clip (K:ℝ) (A m w)|
      rw [←mul_sub,abs_mul]
      simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg (A m w-clip (K:ℝ) (A m w))))
    (X m) (Y m) (fun u t=>by
      exact ((C.localizedGaussianField_stopped_characteristics H (ε m) (n m) t u).1 i).trans
        (congrArg (fun g=>planarPathCoefficientIntegral g d.T hT.le
          (min t (planarPathExit d.T hT.le (R m) u)) u) (hscale (ε m)))) (fun _ _=>rfl)
  have hsub : ∀ᵐu∂(P m:Measure _),u∈{u | r<dist (X m u) (Y m u)} →
      u∈{u | r≤planarPathCoefficientIntegral E d.T hT.le (planarPathExit d.T hT.le (R m) u) u} := by
    filter_upwards [hdist] with u hu
    intro h
    exact le_of_lt (h.trans_le hu)
  have hprob := ENNReal.ofReal_le_ofReal (hK (ε m) (hε m) (P m) (R m) (hd m)).le
  have hh : (P m:Measure _) {u | r≤planarPathCoefficientIntegral E d.T hT.le
      (planarPathExit d.T hT.le (R m) u) u}≤ENNReal.ofReal δ := by
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hprob
  exact (measure_mono_ae hsub).trans hh

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
