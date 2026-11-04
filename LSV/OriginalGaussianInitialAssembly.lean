import LSV.PeriodicGaussianInitialDensity
import LSV.OriginalPeriodicCoefficientAssembly

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Transport a centred periodic field to the integration rectangle. -/
theorem PeriodicXY.centeredToRectangle {f : ℝ × ℝ → ℝ} {Lx Ly : ℝ}
    (hf : PeriodicXY f Lx Ly) :
    PeriodicXY (fun z => f (z.1-Lx/2,z.2-Ly/2)) Lx Ly := by
  constructor
  · intro y x
    change f (x+Lx-Lx/2,y-Ly/2)=f (x-Lx/2,y-Ly/2)
    rw [show x+Lx-Lx/2=(x-Lx/2)+Lx by ring]
    exact hf.1 (y-Ly/2) (x-Lx/2)
  · intro x y
    change f (x-Lx/2,y+Ly-Ly/2)=f (x-Lx/2,y-Ly/2)
    rw [show y+Ly-Ly/2=(y-Ly/2)+Ly by ring]
    exact hf.2 (x-Lx/2) (y-Ly/2)

/-- The book uses centred coordinates; Fourier integrals use [0,Lx]×[0,Ly].
All five coefficients must be translated together with the initial density. -/
def PeriodicLSVCoefficients.centeredToRectangle (c : PeriodicLSVCoefficients) :
    PeriodicLSVCoefficients where
  Lx := c.Lx
  Ly := c.Ly
  hLx := c.hLx
  hLy := c.hLy
  V := fun z => c.V (z.1-c.Lx/2,z.2-c.Ly/2)
  rho := fun z => c.rho (z.1-c.Lx/2,z.2-c.Ly/2)
  a := fun x => c.a (x-c.Lx/2)
  eta := fun y => c.eta (y-c.Ly/2)
  b := fun y => c.b (y-c.Ly/2)
  sV := c.sV.comp ((contDiff_fst.sub contDiff_const).prodMk
    (contDiff_snd.sub contDiff_const))
  srho := c.srho.comp ((contDiff_fst.sub contDiff_const).prodMk
    (contDiff_snd.sub contDiff_const))
  sa := c.sa.comp (contDiff_id.sub contDiff_const)
  seta := c.seta.comp (contDiff_id.sub contDiff_const)
  sb := c.sb.comp (contDiff_id.sub contDiff_const)
  pV := fun z => c.pV _
  pa := fun x => c.pa _
  peta := fun y => c.peta _
  per_V := c.per_V.centeredToRectangle
  per_rho := c.per_rho.centeredToRectangle
  per_a := by
    intro x
    change c.a (x+c.Lx-c.Lx/2)=c.a (x-c.Lx/2)
    rw [show x+c.Lx-c.Lx/2=(x-c.Lx/2)+c.Lx by ring]
    exact c.per_a _
  per_eta := by
    intro y
    change c.eta (y+c.Ly-c.Ly/2)=c.eta (y-c.Ly/2)
    rw [show y+c.Ly-c.Ly/2=(y-c.Ly/2)+c.Ly by ring]
    exact c.per_eta _
  per_b := by
    intro y
    change c.b (y+c.Ly-c.Ly/2)=c.b (y-c.Ly/2)
    rw [show y+c.Ly-c.Ly/2=(y-c.Ly/2)+c.Ly by ring]
    exact c.per_b _

/-- One concrete variance schedule, compatible with every original positive
Gaussian exponent. Its dependence on that exponent only chooses the approximation. -/
def initialGaussianVariance (n : ℕ) (lam : ℝ) : ℝ :=
  min (1/(4*((n:ℝ)+1))) (1/(8*(lam+1)))

theorem initialGaussianVariance_positive (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    0 < initialGaussianVariance n lam := by
  dsimp [initialGaussianVariance]
  apply lt_min <;> positivity

theorem initialGaussianVariance_small (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    initialGaussianVariance n lam ≤ 1/(4*((n:ℝ)+1)) ∧
      8*lam*initialGaussianVariance n lam ≤ 1 := by
  refine ⟨min_le_left _ _,?_⟩
  have hb : initialGaussianVariance n lam ≤ 1/(8*(lam+1)) := min_le_right _ _
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 8*lam by positivity)
  have hd : 0 < 8*(lam+1) := by positivity
  have he : (8*lam)*(1/(8*(lam+1))) ≤ 1 := by
    rw [mul_one_div,div_le_one hd]
    linarith
  exact hh.trans he

theorem initialGaussianVariance_tendsto (lam : ℝ) (hlam : 0 ≤ lam) :
    Tendsto (fun n => initialGaussianVariance n lam) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (1/4:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply squeeze_zero (fun n => (initialGaussianVariance_positive n lam hlam).le)
    (fun n => ?_) hlim
  convert (initialGaussianVariance_small n lam hlam).1 using 1 <;>
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

namespace OriginalLSVCoefficientValues

/-- Concrete approximations expressed in the rectangle coordinates. -/
def rectangleCoefficients (d : OriginalLSVCoefficientValues) (n : ℕ) (t : ℝ) :
    PeriodicLSVCoefficients := (d.periodicCoefficients n t).centeredToRectangle

theorem rectangleCoefficients_identification (d : OriginalLSVCoefficientValues)
    (n : ℕ) (t : ℝ) :
    (d.rectangleCoefficients n t).a=(fun x =>
      (d.periodicCoefficients n t).a (x-driftTorusRadius n)) ∧
    (d.rectangleCoefficients n t).eta=(fun y =>
      (d.periodicCoefficients n t).eta (y-driftTorusRadius n)) ∧
    (d.rectangleCoefficients n t).b=(fun y =>
      (d.periodicCoefficients n t).b (y-driftTorusRadius n)) ∧
    (d.rectangleCoefficients n t).V=(fun z =>
      (d.periodicCoefficients n t).V (z.1-driftTorusRadius n,z.2-driftTorusRadius n)) ∧
    (d.rectangleCoefficients n t).rho=(fun z =>
      (d.periodicCoefficients n t).rho (z.1-driftTorusRadius n,z.2-driftTorusRadius n)) := by
  have hR : (2*driftTorusRadius n)/2=driftTorusRadius n := by ring
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [rectangleCoefficients,PeriodicLSVCoefficients.centeredToRectangle,
    show (d.periodicCoefficients n t).Lx=2*driftTorusRadius n from rfl,
    show (d.periodicCoefficients n t).Ly=2*driftTorusRadius n from rfl,hR,and_self]

/-- Original coefficients and original initial law produce the complete smooth
positive initial LSV data on the SAME expanding torus. There is no scalar PDE
solution hidden in this definition. -/
def initialData (d : OriginalLSVCoefficientValues) (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) : TorusLSVData :=
  (d.rectangleCoefficients n 0).gaussianInitialData (initialGaussianVariance n lam)
    (initialGaussianVariance_positive n lam hlam) μ₀

theorem initialData_mass (d : OriginalLSVCoefficientValues) (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    rectIntegral (d.initialData n lam hlam μ₀).Lx (d.initialData n lam hlam μ₀).Ly
      (fun x y => (d.initialData n lam hlam μ₀).p (x,y))=1 :=
  (d.rectangleCoefficients n 0).gaussianInitialData_mass _ _ μ₀

theorem initialData_marginal (d : OriginalLSVCoefficientValues) (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    (d.initialData n lam hlam μ₀).q=
      gaussianInitialMarginal (2*driftTorusRadius n) (initialGaussianVariance n lam) μ₀ :=
  (d.rectangleCoefficients n 0).gaussianInitialData_marginal _ _ μ₀

end OriginalLSVCoefficientValues
end
end LSV
