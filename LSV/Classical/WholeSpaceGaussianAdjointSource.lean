import LSV.SpatialC2JetLinearity
import LSV.Classical.WholeSpaceGaussianLocalC2Budgets
import LSV.Classical.WholeSpaceGaussianFluxJets
import LSV.Classical.WholeSpaceGaussianGenerator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- The adjoint of the smoothed LSV coefficients is expressed through the
four genuine coefficient-law fluxes. Only spatial C2 regularity is used. -/
theorem spatialAdjointDensity_eq_flux_jets
    (b : Fin 2→ℝ×ℝ→ℝ) (a : Fin 3→ℝ×ℝ→ℝ)
    (p : ℝ×ℝ→ℝ) (F : Fin 4→ℝ×ℝ→ℝ) (ε : ℝ)
    (hp : ContDiff ℝ 2 p) (hF : ∀i,ContDiff ℝ 2 (F i))
    (hb0 : (fun z=>b 0 z*p z)=fun z=>(-1/2:ℝ)*F 0 z)
    (hb1 : (fun z=>b 1 z*p z)=F 3)
    (ha0 : (fun z=>a 0 z*p z)=fun z=>F 0 z+ε*p z)
    (ha1 : (fun z=>a 1 z*p z)=F 1)
    (ha2 : (fun z=>a 2 z*p z)=fun z=>F 2 z+ε*p z)
    (z : ℝ×ℝ) :
    spatialAdjointDensity b a p z=
      ε/2*(spatialTestJet p 3 z+spatialTestJet p 5 z)+
        (spatialTestJet (F 0) 3 z+spatialTestJet (F 0) 1 z)/2+
        spatialTestJet (F 1) 4 z+spatialTestJet (F 2) 5 z/2-
        spatialTestJet (F 3) 2 z := by
  change -spatialTestJet (fun y=>b 0 y*p y) 1 z-
    spatialTestJet (fun y=>b 1 y*p y) 2 z+
    spatialTestJet (fun y=>a 0 y*p y) 3 z/2+
    spatialTestJet (fun y=>a 1 y*p y) 4 z+
    spatialTestJet (fun y=>a 2 y*p y) 5 z/2=_
  rw [hb0,hb1,ha0,ha1,ha2,
    spatialTestJet_c2_const_mul (-1/2) (F 0) (hF 0),
    spatialTestJet_c2_add (F 0) (fun z=>ε*p z) (hF 0) (contDiff_const.mul hp),
    spatialTestJet_c2_add (F 2) (fun z=>ε*p z) (hF 2) (contDiff_const.mul hp),
    spatialTestJet_c2_const_mul ε p hp,spatialTestJet_c2_const_mul ε p hp]
  ring

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Identification of the actual strong source with the actual adjoint.
The equality holds for every spatial point on one common full-measure set
of times. No time derivative of an original coefficient is assumed. -/
theorem timeGaussianStrongSource_eq_adjoint (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐt∂compactTimeMeasure d.T,∀z,
      C.timeGaussianStrongSource ε (t,z)=
        spatialAdjointDensity
          (fun i y=>C.timeGaussianDrift ε i (t,y))
          (fun i y=>C.timeGaussianCovariance ε i (t,y))
          (fun y=>C.timeGaussianDensity ε (t,y)) z := by
  filter_upwards [C.generatorCoefficientVector_integrable_slices H,
    C.timeGaussianFluxJet_actual H ε hε,ae_restrict_mem measurableSet_Icc]
    with t hi hj ht
  let p : ℝ×ℝ→ℝ:=fun y=>C.timeGaussianDensity ε (t,y)
  let F : Fin 4→ℝ×ℝ→ℝ:=fun i y=>C.timeGaussianFluxVector ε i (t,y)
  let b : Fin 2→ℝ×ℝ→ℝ:=fun i y=>C.timeGaussianDrift ε i (t,y)
  let a : Fin 3→ℝ×ℝ→ℝ:=fun i y=>C.timeGaussianCovariance ε i (t,y)
  have hp : ContDiff ℝ 2 p:=C.timeGaussianDensity_contDiff_two ε hε t ht.1
  have hF (i : Fin 4) : ContDiff ℝ 2 (F i):=
    spatialGaussianLawWeight_contDiff_two (C.law t) (ε*(1+t))
      (mul_pos hε (by linarith [ht.1])) _
      ((C.generatorCoefficientVector_measurable H i).comp (measurable_const.prodMk measurable_id)) (hi i)
  have hf (i : Fin 4) (y : ℝ×ℝ) :=
    C.timeGaussianFluxVector_eq_density ε hε i (t,y) ht.1
  have hb0 : (fun y=>b 0 y*p y)=fun y=>(-1/2:ℝ)*F 0 y := by
    funext y
    dsimp only [b,p,F]
    rw [hf 0 y]
    change (-C.timeGaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density) (t,y)/2)*_=
      (-1/2:ℝ)*(C.timeGaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density) (t,y)*_)
    ring
  have hb1 : (fun y=>b 1 y*p y)=F 3 := by
    funext y
    exact (hf 3 y).symm
  have ha0 : (fun y=>a 0 y*p y)=fun y=>F 0 y+ε*p y := by
    funext y
    dsimp only [a,p,F]
    rw [hf 0 y]
    change (C.timeGaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density) (t,y)+ε)*_=
      C.timeGaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density) (t,y)*_+ε*_
    ring
  have ha1 : (fun y=>a 1 y*p y)=F 1 := by
    funext y
    exact (hf 1 y).symm
  have ha2 : (fun y=>a 2 y*p y)=fun y=>F 2 y+ε*p y := by
    funext y
    dsimp only [a,p,F]
    rw [hf 2 y]
    change (C.timeGaussianCoefficient ε (fun u=>d.eta (u.1,u.2.2)^2) (t,y)+ε)*_=
      C.timeGaussianCoefficient ε (fun u=>d.eta (u.1,u.2.2)^2) (t,y)*_+ε*_
    ring
  intro z
  have hid:=spatialAdjointDensity_eq_flux_jets b a p F ε hp hF hb0 hb1 ha0 ha1 ha2 z
  have hd (j : Fin 6) := congrFun (C.timeGaussianDensityJet_actual ε hε t ht.1 j) z
  have hfj (i : Fin 4) (j : Fin 6) := congrFun (hj i j) z
  change spatialAdjointDensity b a p z=_ at hid
  change C.timeGaussianStrongSource ε (t,z)=spatialAdjointDensity b a p z
  rw [hid]
  dsimp only [p,F]
  rw [hd 3,hd 5,hfj 0 3,hfj 0 1,hfj 1 4,hfj 2 5,hfj 3 2]
  rfl

/-- The real strong source is the six-jet adjoint combination required
for freezing the density in time. All product and derivative identities
are proved from the same Gaussian-regularized curve. -/
theorem timeGaussianStrongSource_eq_adjoint_jet_sum (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐt∂compactTimeMeasure d.T,∀z,
      C.timeGaussianStrongSource ε (t,z)=
        ∑i : Fin 6,spatialAdjointJetCoefficients
          (fun j y=>C.timeGaussianDrift ε j (t,y))
          (fun j y=>C.timeGaussianCovariance ε j (t,y)) i z*
          spatialTestJet (fun y=>C.timeGaussianDensity ε (t,y)) i z := by
  filter_upwards [C.timeGaussianStrongSource_eq_adjoint H ε hε,
    C.timeGaussianCoefficients_contDiff_two H ε hε,ae_restrict_mem measurableSet_Icc]
    with t hs hc ht
  intro z
  rw [hs z]
  exact spatialAdjointDensity_eq_jet_sum _ _ _ hc.2 hc.1
    (C.timeGaussianDensity_contDiff_two ε hε t ht.1) z

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
