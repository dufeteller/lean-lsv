import LSV.ScalarCurveTimeShift
import LSV.ScalarLipschitzRepresentative
import LSV.ScalarEulerFrozenDuhamel

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Translation of restricted Lebesgue time is measure preserving. -/
theorem scalar_time_translation_measurePreserving (T r : ℝ) :
    MeasurePreserving (fun u : ℝ=>r+u) (volume.restrict (Icc 0 (T-r)))
      (volume.restrict (Icc r T)) := by
  have h := (measurePreserving_add_left volume r).restrict_preimage (s:=Icc r T) measurableSet_Icc
  have he : (fun u : ℝ=>r+u) ⁻¹' Icc r T=Icc 0 (T-r) := by
    ext u
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rwa [he] at h

/-- The same translation preserves space-time Lebesgue measure on a slab. -/
theorem scalar_slab_translation_measurePreserving (T r : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ=>(r+z.1,z.2))
      (volume.restrict {z : ℝ × ℝ|z.1∈Icc 0 (T-r)})
      (volume.restrict {z : ℝ × ℝ|z.1∈Icc r T}) := by
  have h := (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) (r,0)).restrict_preimage
    (s:={z : ℝ × ℝ|z.1∈Icc r T}) (measurableSet_Icc.preimage measurable_fst)
  have he : (fun z : ℝ × ℝ=>(r,0)+z) ⁻¹' {z : ℝ × ℝ|z.1∈Icc r T}=
      {z : ℝ × ℝ|z.1∈Icc 0 (T-r)} := by
    ext z
    simp only [mem_preimage,mem_setOf_eq,Prod.fst_add,mem_Icc]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [he] at h
  have hf : (fun z : ℝ × ℝ => (r,0)+z) =
      (fun z : ℝ × ℝ => (r+z.1,z.2)) := by
    funext z
    ext <;> simp
  rw [hf] at h
  exact h

namespace ScalarLipschitzRepresentative

/-- One fixed representative is translated on a restart, so all restart
kernels belong to the same coefficient rather than to independently chosen
null-set modifications. -/
def timeShift {a : ℝ × ℝ → ℝ} {T lo hi : ℝ} {K : ℝ≥0}
    (rep : ScalarLipschitzRepresentative a T lo hi K)
    (r : ℝ) (hr : r∈Icc 0 T) :
    ScalarLipschitzRepresentative (scalarTimeShiftCoefficient a r) (T-r) lo hi K where
  coefficient := scalarTimeShiftCoefficient rep.coefficient r
  measurable := scalarTimeShiftCoefficient_measurable rep.coefficient rep.measurable r
  bounds := fun t x=>rep.bounds (r+t) x
  lipschitz := fun t=>rep.lipschitz (r+t)
  equal_ae := (scalar_time_translation_measurePreserving T r).quasiMeasurePreserving.ae
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hr.1 le_rfl) rep.equal_ae)

end ScalarLipschitzRepresentative

namespace OriginalLSVCoefficientValues

/-- Actual scalar coefficient data for a restart. Auxiliary factor values are
only restricted to the shorter horizon; scalar variance is translated. -/
def scalarRestart (d : OriginalLSVCoefficientValues) (r : ℝ) (hr : r∈Icc 0 d.T) :
    OriginalLSVCoefficientValues := by
  have hsub : Icc (0:ℝ) (d.T-r)⊆Icc 0 d.T :=
    fun t ht=>⟨ht.1,by linarith [ht.2,hr.1]⟩
  exact { d with
    T:=d.T-r
    a:=scalarTimeShiftCoefficient d.a r
    a_measurable:=scalarTimeShiftCoefficient_measurable d.a d.a_measurable r
    a_bounds:=scalarTimeShiftCoefficient_bounds d.a d.T r d.amin d.amax hr d.a_bounds
    eta_bounds:=fun t ht y=>d.eta_bounds t (hsub ht) y
    rho_bound:=fun t ht x y=>d.rho_bound t (hsub ht) x y
    b_growth:=fun e he=>by
      obtain ⟨C,hC,hb⟩:=d.b_growth e he
      exact ⟨C,hC,fun t ht y=>hb t (hsub ht) y⟩
    b_one_sided:=fun t ht y=>d.b_one_sided t (hsub ht) y
    eta_inverse_growth:=fun e he=>by
      obtain ⟨C,hC,hb⟩:=d.eta_inverse_growth e he
      exact ⟨C,hC,fun t ht y=>hb t (hsub ht) y⟩
    ell_subquadratic:=fun e he=>by
      obtain ⟨C,hC,hb⟩:=d.ell_subquadratic e he
      exact ⟨C,hC,fun t ht x y=>hb t (hsub ht) x y⟩ }

/-- Original weak H1 hypotheses are transported, not strengthened, on a restart. -/
theorem scalarRestart_H1 (d : OriginalLSVCoefficientValues) (r : ℝ) (hr : r∈Icc 0 d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ|z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ|z.1∈Icc 0 (d.T-r)},
      |scalarTimeShiftCoefficient D r z|+|scalarTimeShiftCoefficient DD r z|≤K) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 (d.T-r)),
      HasWeakScalarDerivative (fun x=>(d.scalarRestart r hr).a (t,x))
        (fun x=>scalarTimeShiftCoefficient D r (t,x)) ∧
      HasWeakScalarDerivative (fun x=>scalarTimeShiftCoefficient D r (t,x))
        (fun x=>scalarTimeShiftCoefficient DD r (t,x))) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 (d.T-r)),Continuous (fun x=>(d.scalarRestart r hr).a (t,x))) := by
  have hsub : Icc r d.T⊆Icc 0 d.T := Icc_subset_Icc hr.1 le_rfl
  refine ⟨?_,?_,?_⟩
  · exact (scalar_slab_translation_measurePreserving d.T r).quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset (fun z hz=>hsub hz) hb)
  · exact (scalar_time_translation_measurePreserving d.T r).quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset hsub hsec)
  · exact (scalar_time_translation_measurePreserving d.T r).quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset hsub hc)

/-- A genuine Dirac-initial analytic curve for every restart, obtained by
instantiating the existing scalar construction with transported original data. -/
theorem scalarRestart_exists_score_density_curve
    (d : OriginalLSVCoefficientValues) (r : ℝ) (hr : r∈Ico 0 d.T) (x : ℝ)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ|z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃q : ℝ → ProbabilityMeasure ℝ,HasScalarScoreDensityCurve q (scalarTimeShiftCoefficient d.a r) (d.T-r) ∧
      (q 0 : Measure ℝ)=Measure.dirac x := by
  let dr:=d.scalarRestart r ⟨hr.1,hr.2.le⟩
  have hH1:=d.scalarRestart_H1 r ⟨hr.1,hr.2.le⟩ D DD K hb hsec hc
  let μ₀ : ProbabilityMeasure (ℝ × ℝ):=⟨Measure.dirac (x,0),by infer_instance⟩
  obtain ⟨q,hq,hzero,-,-⟩:=dr.scalarCenteredLaw_exists_unique_density_curve
    (sub_pos.mpr hr.2) 0 le_rfl μ₀ (scalarTimeShiftCoefficient D r) (scalarTimeShiftCoefficient DD r)
    K hK (scalarTimeShiftCoefficient_measurable D hD r) (scalarTimeShiftCoefficient_measurable DD hDD r)
    hH1.1 hH1.2.1 hH1.2.2
  refine ⟨q,hq,?_⟩
  rw [hzero,ProbabilityMeasure.toMeasure_map]
  exact Measure.map_dirac' measurable_fst (x,0)

/-- A genuine Dirac curve at any start time for the same all-time
Lipschitz representative. The original H1 assumptions are the only analytic
input: no family of solutions is supplied as a premise. -/
theorem scalarRestart_exists_representative_score_density_curve
    (d : OriginalLSVCoefficientValues)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ|z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
    (L : ℝ≥0) (rep : ScalarLipschitzRepresentative d.a d.T d.amin d.amax L)
    (s x : ℝ) (hs0 : 0≤s) (hsT : s<d.T) :
    ∃q : ℝ → ProbabilityMeasure ℝ,
      HasScalarScoreDensityCurve q (scalarTimeShiftCoefficient rep.coefficient s) (d.T-s) ∧
      (q 0 : Measure ℝ)=Measure.dirac x := by
  obtain ⟨q,hq,hq0⟩:=d.scalarRestart_exists_score_density_curve s ⟨hs0,hsT⟩ x
    D DD K hK hD hDD hb hsec hc
  exact ⟨q,hq.lipschitzRepresentative (rep.timeShift s ⟨hs0,hsT.le⟩),hq0⟩

end OriginalLSVCoefficientValues
end
end LSV
