import LSV.ExponentialCalibratedFlux
import LSV.PeriodicMarginalClosure

open MeasureTheory Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

/-- Compact integration preserves continuity of a family with finite
parameters. The rectangle is unnormalised and no domination is assumed. -/
theorem rectIntegral_parameter_continuous {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] [LocallyCompactSpace E]
    (Lx Ly : ℝ) (F : E → ℝ × ℝ → ℝ)
    (hF : Continuous (fun w : E × (ℝ × ℝ) => F w.1 w.2)) :
    Continuous (fun e => rectIntegral Lx Ly (fun x y => F e (x,y))) := by
  have hy : Continuous (fun w : E × ℝ => ∫ y in Icc 0 Ly, F w.1 (w.2,y)) := by
    apply continuous_parametric_integral_of_continuous (μ := volume) (s := Icc 0 Ly) _ isCompact_Icc
    exact hF.comp ((continuous_fst.fst).prodMk (continuous_fst.snd.prodMk continuous_snd))
  exact continuous_parametric_integral_of_continuous hy isCompact_Icc

namespace PeriodicLSVCoefficients

def priceTestKernel (d : PeriodicLSVCoefficients) (φ : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  d.a w.1/2*(partialX (partialX φ) w-partialX φ w)
def factorTestKernel (d : PeriodicLSVCoefficients) (φ : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  (d.eta w.2)^2/2*partialY (partialY φ) w+d.b w.2*partialY φ w
def mixedTestKernel (d : PeriodicLSVCoefficients) (φ : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  d.rho w*d.eta w.2*Real.sqrt (d.a w.1)*partialY (partialX φ) w

theorem priceTestKernel_continuous (d : PeriodicLSVCoefficients) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) : Continuous (d.priceTestKernel φ) :=
  ((d.sa.continuous.comp continuous_fst).div_const 2).mul
    ((smooth_partialX _ (smooth_partialX _ hφ)).continuous.sub (smooth_partialX _ hφ).continuous)

theorem factorTestKernel_continuous (d : PeriodicLSVCoefficients) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) : Continuous (d.factorTestKernel φ) :=
  ((((d.seta.continuous.comp continuous_snd).pow 2).div_const 2).mul
    (smooth_partialY _ (smooth_partialY _ hφ)).continuous).add
      ((d.sb.continuous.comp continuous_snd).mul (smooth_partialY _ hφ).continuous)

theorem mixedTestKernel_continuous (d : PeriodicLSVCoefficients) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) : Continuous (d.mixedTestKernel φ) :=
  ((d.srho.continuous.mul (d.seta.continuous.comp continuous_snd)).mul
    ((d.sa.continuous.comp continuous_fst).sqrt)).mul
      (smooth_partialY _ (smooth_partialX _ hφ)).continuous

/-- The tested nonlinear operator is expressed with its actual density and
its actual calibrated flux, identified by expDensity_calibrated_flux. -/
def exponentialWeakPairing (d : PeriodicLSVCoefficients) (q : ℝ → ℝ)
    (z φ : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y =>
    d.priceTestKernel φ (x,y)*expDensity d.Ly q (tiltedEntropyPotential d.V z) (x,y)+
    d.factorTestKernel φ (x,y)*expDensity d.Ly q z (x,y)+
    d.mixedTestKernel φ (x,y)*(Real.sqrt (expDensity d.Ly q (tiltedEntropyPotential d.V z) (x,y))*
      Real.sqrt (expDensity d.Ly q z (x,y))))

theorem exponentialWeakPairing_continuous {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] [LocallyCompactSpace E]
    (d : PeriodicLSVCoefficients) (q : ℝ → ℝ) (Z : E → ℝ × ℝ → ℝ)
    (φ : ℝ × ℝ → ℝ) (hq : Continuous q)
    (hZ : Continuous (fun w : E × (ℝ × ℝ) => Z w.1 w.2))
    (hφ : ContDiff ℝ ∞ φ) : Continuous (fun e => d.exponentialWeakPairing q (Z e) φ) := by
  have hp := expDensity_parameter_continuous d.Ly d.hLy q Z hq hZ
  have ht : Continuous (fun w : E × (ℝ × ℝ) => tiltedEntropyPotential d.V (Z w.1) w.2) :=
    hZ.add ((d.sV.continuous.log (fun w => ne_of_gt (d.pV w))).comp continuous_snd)
  have hF := expDensity_parameter_continuous d.Ly d.hLy q
    (fun e => tiltedEntropyPotential d.V (Z e)) hq ht
  unfold exponentialWeakPairing
  apply rectIntegral_parameter_continuous d.Lx d.Ly (fun e w =>
    d.priceTestKernel φ w*expDensity d.Ly q (tiltedEntropyPotential d.V (Z e)) w+
    d.factorTestKernel φ w*expDensity d.Ly q (Z e) w+
    d.mixedTestKernel φ w*(Real.sqrt (expDensity d.Ly q (tiltedEntropyPotential d.V (Z e)) w)*
      Real.sqrt (expDensity d.Ly q (Z e) w)))
  exact ((((d.priceTestKernel_continuous φ hφ).comp continuous_snd).mul hF).add
    (((d.factorTestKernel_continuous φ hφ).comp continuous_snd).mul hp)).add
      (((d.mixedTestKernel_continuous φ hφ).comp continuous_snd).mul (hF.sqrt.mul hp.sqrt))

variable {ι : Type*} [Fintype ι]

def finiteWeakResidual (d : PeriodicLSVCoefficients) (q : ℝ → ℝ) (pOld : ℝ × ℝ → ℝ)
    (τ : ℝ) (B : ι → ℝ × ℝ → ℝ) (c : ι → ℝ) (i : ι) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y =>
    (expDensity d.Ly q (finiteEntropyPotential B c) (x,y)-pOld (x,y))*B i (x,y))/τ-
    d.exponentialWeakPairing q (finiteEntropyPotential B c) (B i)

/-- The finite nonlinear residual map is ACTUALLY constructed and proved
continuous. No map or continuity premise stands in for the LSV system.
The topological existence of a zero is a separate remaining step. -/
theorem finiteWeakResidual_continuous (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (pOld : ℝ × ℝ → ℝ) (τ : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hq : Continuous q) (hpOld : Continuous pOld) (hB : ∀ i, ContDiff ℝ ∞ (B i)) :
    Continuous (d.finiteWeakResidual q pOld τ B) := by
  apply continuous_pi
  intro i
  have hZ := finiteEntropyPotential_continuous B (fun j => (hB j).continuous)
  have hp := expDensity_parameter_continuous d.Ly d.hLy q (finiteEntropyPotential B) hq hZ
  have hI : Continuous (fun c => rectIntegral d.Lx d.Ly (fun x y =>
      (expDensity d.Ly q (finiteEntropyPotential B c) (x,y)-pOld (x,y))*B i (x,y))) := by
    apply rectIntegral_parameter_continuous d.Lx d.Ly (fun c w =>
      (expDensity d.Ly q (finiteEntropyPotential B c) w-pOld w)*B i w)
    exact (hp.sub (hpOld.comp continuous_snd)).mul ((hB i).continuous.comp continuous_snd)
  exact (hI.div_const τ).sub (d.exponentialWeakPairing_continuous q (finiteEntropyPotential B)
    (B i) hq hZ (hB i))
end PeriodicLSVCoefficients
end
end LSV
