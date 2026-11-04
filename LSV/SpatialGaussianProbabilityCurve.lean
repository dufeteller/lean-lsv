import LSV.SpatialGaussianLawC1
import LSV.SpatialGaussianWeightedPairing
import LSV.PeriodicGaussianTestIdentity
import LSV.ContinuousDensityProbability
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- A fixed standard Gaussian in two coordinates. -/
def spatialStandardGaussian : ProbabilityMeasure (ℝ×ℝ) :=
  ⟨(gaussianReal 0 1).prod (gaussianReal 0 1),by infer_instance⟩

/-- The law of an original random point plus an independent Gaussian.
The definition also makes sense at variance zero, where it is the original law. -/
def spatialGaussianSmoothedLaw (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ) :
    ProbabilityMeasure (ℝ×ℝ) :=
  ((diracProba A).prod (μ.prod spatialStandardGaussian)).map
    (fun w : ℝ×((ℝ×ℝ)×(ℝ×ℝ))=>w.2.1+Real.sqrt w.1 • w.2.2)

theorem spatialGaussianSmoothedLaw_joint_continuous :
    Continuous (fun w : ProbabilityMeasure (ℝ×ℝ)×ℝ=>spatialGaussianSmoothedLaw w.1 w.2) := by
  have hp : Continuous (fun w : ProbabilityMeasure (ℝ×ℝ)×ℝ=>
      (diracProba w.2).prod (w.1.prod spatialStandardGaussian)) :=
    ProbabilityMeasure.continuous_prod.comp ((continuous_diracProba.comp continuous_snd).prodMk
      (ProbabilityMeasure.continuous_prod.comp (continuous_fst.prodMk continuous_const)))
  exact (ProbabilityMeasure.continuous_map (by fun_prop : Continuous
    (fun w : ℝ×((ℝ×ℝ)×(ℝ×ℝ))=>w.2.1+Real.sqrt w.1 • w.2.2))).comp hp

theorem spatialGaussianSmoothedLaw_pairing
    (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ) (φ : (ℝ×ℝ) →ᵇ ℝ) :
    (∫z,φ z ∂(spatialGaussianSmoothedLaw μ A : Measure (ℝ×ℝ)))=
      ∫x,∫g,φ (x+Real.sqrt A • g) ∂(spatialStandardGaussian : Measure (ℝ×ℝ))
        ∂(μ : Measure (ℝ×ℝ)) := by
  let F:=fun w : ℝ×((ℝ×ℝ)×(ℝ×ℝ))=>w.2.1+Real.sqrt w.1 • w.2.2
  have hF : Continuous F:=by fun_prop
  have hi : Integrable (fun w=>φ (F w))
      (((diracProba A).prod (μ.prod spatialStandardGaussian)) : Measure (ℝ×((ℝ×ℝ)×(ℝ×ℝ)))) :=
    (integrable_const ‖φ‖).mono' (φ.continuous.comp hF).aestronglyMeasurable
      (ae_of_all _ (fun w=>φ.norm_coe_le_norm _))
  change (∫z,φ z ∂Measure.map F _) = _
  rw [integral_map_of_stronglyMeasurable hF.measurable φ.continuous.stronglyMeasurable]
  change (∫w,φ (F w) ∂(Measure.dirac A).prod
    ((μ : Measure (ℝ×ℝ)).prod (spatialStandardGaussian : Measure (ℝ×ℝ))))=_
  rw [integral_prod (μ:=Measure.dirac A)
    (ν:=(μ : Measure (ℝ×ℝ)).prod (spatialStandardGaussian : Measure (ℝ×ℝ))) _ hi,integral_dirac]
  dsimp only [F]
  have hi' : Integrable (fun w : (ℝ×ℝ)×(ℝ×ℝ)=>φ (w.1+Real.sqrt A • w.2))
      ((μ : Measure (ℝ×ℝ)).prod (spatialStandardGaussian : Measure (ℝ×ℝ))) :=
    (integrable_const ‖φ‖).mono' (φ.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ (fun w=>φ.norm_coe_le_norm _))
  exact integral_prod _ hi'

theorem spatialGaussianSmoothedLaw_zero (μ : ProbabilityMeasure (ℝ×ℝ)) :
    spatialGaussianSmoothedLaw μ 0=μ := by
  apply Subtype.ext
  change (spatialGaussianSmoothedLaw μ 0 : Measure (ℝ×ℝ))=(μ : Measure (ℝ×ℝ))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [spatialGaussianSmoothedLaw_pairing]
  simp

/-- The positive-variance probability is constructed directly from its
actual density, whose mass and positivity were proved independently. -/
def spatialGaussianDensityLaw (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ) (hA : 0<A) :
    ProbabilityMeasure (ℝ×ℝ) :=
  ⟨volume.withDensity (fun z=>ENNReal.ofReal (spatialGaussianLawDensity μ A z)),
    withDensity_probability volume _ (spatialGaussianLawDensity_integrable_mass μ A hA).1
      (ae_of_all _ (fun z=>(spatialGaussianLawDensity_positive μ A hA z).le))
      (spatialGaussianLawDensity_integrable_mass μ A hA).2⟩


/-- Exact density of the affine image of the fixed standard Gaussian. -/
theorem spatialStandardGaussian_affine_density (A : ℝ) (hA : 0<A) (x : ℝ×ℝ) :
    Measure.map (fun g : ℝ×ℝ=>x+Real.sqrt A • g)
        (spatialStandardGaussian : Measure (ℝ×ℝ))=
      volume.withDensity (fun z=>ENNReal.ofReal (spatialGaussianKernel A (z-x))) := by
  have hmap : (fun g : ℝ×ℝ=>x+Real.sqrt A • g)=
      Prod.map (fun u : ℝ=>x.1+Real.sqrt A*u) (fun v : ℝ=>x.2+Real.sqrt A*v) := by
    funext g; rfl
  have hv : (⟨A,hA.le⟩ : NNReal)=A.toNNReal:=
    (Real.toNNReal_of_nonneg hA.le).symm
  have hg (c : ℝ) : Measure.map (fun u : ℝ=>c+Real.sqrt A*u) (gaussianReal 0 1)=
      gaussianReal c A.toNNReal:=
    (standardGaussian_affine_map A c hA.le).trans (congrArg (gaussianReal c) hv)
  have hne : A.toNNReal≠0:=by positivity
  have hprod := prod_withDensity (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ))
    (measurable_gaussianPDF x.1 A.toNNReal) (measurable_gaussianPDF x.2 A.toNNReal)
  calc
    _=(Measure.map (fun u : ℝ=>x.1+Real.sqrt A*u) (gaussianReal 0 1)).prod
        (Measure.map (fun v : ℝ=>x.2+Real.sqrt A*v) (gaussianReal 0 1)) := by
      rw [hmap]; exact (Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)).symm
    _=(gaussianReal x.1 A.toNNReal).prod (gaussianReal x.2 A.toNNReal):=
      congrArg₂ Measure.prod (hg x.1) (hg x.2)
    _=((volume : Measure ℝ).prod volume).withDensity
        (fun z=>gaussianPDF x.1 A.toNNReal z.1*gaussianPDF x.2 A.toNNReal z.2):=
      (congrArg₂ Measure.prod (gaussianReal_of_var_ne_zero x.1 hne)
        (gaussianReal_of_var_ne_zero x.2 hne)).trans hprod
    _=_:=by
      congr 1
      funext z
      simp only [gaussianPDF,spatialGaussianKernel,Prod.fst_sub,Prod.snd_sub,
        gaussianHeatKernel_sub_eq_pdf A _ _ hA.le,
        ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

/-- Pairing with the smoothed density equals pairing with the independent
Gaussian coupling, for every bounded continuous test. -/
theorem spatialGaussianDensityLaw_eq_smoothed (μ : ProbabilityMeasure (ℝ×ℝ))
    (A : ℝ) (hA : 0<A) : spatialGaussianDensityLaw μ A hA=spatialGaussianSmoothedLaw μ A := by
  apply Subtype.ext
  change (spatialGaussianDensityLaw μ A hA : Measure (ℝ×ℝ))=
    (spatialGaussianSmoothedLaw μ A : Measure (ℝ×ℝ))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  have hp:=spatialGaussianLawWeight_test_pairing μ A hA (fun _=>1)
    measurable_const (integrable_const 1) φ φ.continuous.measurable ‖φ‖ φ.norm_coe_le_norm
  change (∫z,φ z ∂volume.withDensity (fun z=>ENNReal.ofReal (spatialGaussianLawDensity μ A z)))=_
  rw [integral_withDensity_ofReal _ _
    (spatialGaussianLawDensity_contDiff_one μ A hA).continuous.measurable.aemeasurable
    (ae_of_all _ (fun z=>(spatialGaussianLawDensity_positive μ A hA z).le))]
  rw [spatialGaussianSmoothedLaw_pairing]
  have hp' : (∫z,spatialGaussianLawDensity μ A z*φ z)=
      ∫x,(∫z,spatialGaussianKernel A (z-x)*φ z) ∂(μ : Measure (ℝ×ℝ)) := by
    simpa only [spatialGaussianLawDensity,one_mul,mul_comm] using hp.2.2
  rw [hp']
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    dsimp only
    rw [←integral_map_of_stronglyMeasurable (μ:=(spatialStandardGaussian : Measure (ℝ×ℝ))) (by fun_prop : Measurable (fun g : ℝ×ℝ=>x+Real.sqrt A • g))
      φ.continuous.stronglyMeasurable,spatialStandardGaussian_affine_density A hA x]
    have hm : Measurable (fun z : ℝ×ℝ=>spatialGaussianKernel A (z-x)):=
      (spatialGaussianKernel_continuous A).measurable.comp (measurable_id.sub measurable_const)
    exact (integral_withDensity_ofReal _ _ hm.aemeasurable
      (ae_of_all _ (fun z=>(spatialGaussianKernel_positive A hA (z-x)).le)) φ).symm)

theorem spatialGaussianSmoothedLaw_density (μ : ProbabilityMeasure (ℝ×ℝ))
    (A : ℝ) (hA : 0<A) :
    (spatialGaussianSmoothedLaw μ A : Measure (ℝ×ℝ))=
      volume.withDensity (fun z=>ENNReal.ofReal (spatialGaussianLawDensity μ A z)) := by
  rw [←spatialGaussianDensityLaw_eq_smoothed μ A hA]
  rfl

end
end LSV
