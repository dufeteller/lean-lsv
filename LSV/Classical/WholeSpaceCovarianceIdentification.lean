import LSV.Classical.OriginalWholeSpaceGeneratorFlux

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem mixed_square_root_density_identity (a v m p : ℝ)
    (ha : 0≤a) (hv : 0≤v) (hm : 0<m) (hp : 0≤p) :
    Real.sqrt a*(Real.sqrt (v*p/m)*Real.sqrt p)=Real.sqrt (a*v/m)*p := by
  have hvm : 0≤v/m:=div_nonneg hv hm.le
  rw [show v*p/m=(v/m)*p by ring,Real.sqrt_mul hvm]
  calc
    Real.sqrt a*(Real.sqrt (v/m)*Real.sqrt p*Real.sqrt p)=
        (Real.sqrt a*Real.sqrt (v/m))*(Real.sqrt p*Real.sqrt p) := by ring
    _=Real.sqrt (a*(v/m))*p := by rw [←Real.sqrt_mul ha,Real.mul_self_sqrt hp]
    _=_ := by congr 2; ring

namespace OriginalLSVCoefficientValues

/-- The identified generator flux is exactly the diffusion covariance
times the SAME density, including where that density is zero. -/
theorem WholeSpaceDensityCurve.mixed_covariance_identification
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceFluxCore C) :
    ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),
      d.wholeSpaceMixedFlux C.density w=
        d.rho w*d.eta (w.1,w.2.2)*
          Real.sqrt (d.a (w.1,w.2.1)*Real.exp (d.ell w)/
            d.wholeSpaceConditionalMoment C.density (w.1,w.2.1))*C.density w := by
  have ht : ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),w.1∈Icc 0 d.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht] with w hw
  have ha:=d.amin_pos.le.trans (d.a_bounds w.1 hw w.2.1).1
  have hid:=mixed_square_root_density_identity (d.a (w.1,w.2.1)) (Real.exp (d.ell w))
    (d.wholeSpaceConditionalMoment C.density (w.1,w.2.1)) (C.density w)
    ha (Real.exp_pos _).le (H.conditional_positive _) (C.nonnegative w)
  unfold wholeSpaceMixedFlux wholeSpaceCompletedFlux
  calc
    _=(d.rho w*d.eta (w.1,w.2.2))*(Real.sqrt (d.a (w.1,w.2.1))*
      (Real.sqrt (Real.exp (d.ell w)*C.density w/
        d.wholeSpaceConditionalMoment C.density (w.1,w.2.1))*Real.sqrt (C.density w))) := by ring
    _=_ := by rw [hid]; ring

end OriginalLSVCoefficientValues
end
end LSV
