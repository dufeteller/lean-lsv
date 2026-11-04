import LSV.FiniteEntropyParametrization

open MeasureTheory Set
open scoped Topology
namespace LSV
noncomputable section

def tiltedEntropyPotential (V z : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  z w+Real.log (V w)

theorem tiltedEntropyPotential_continuous (V z : ℝ × ℝ → ℝ)
    (hV : Continuous V) (hVp : ∀ w, 0 < V w) (hz : Continuous z) :
    Continuous (tiltedEntropyPotential V z) :=
  hz.add (hV.log (fun w => ne_of_gt (hVp w)))

theorem expPartition_tilted (Ly : ℝ) (V z : ℝ × ℝ → ℝ) (hV : ∀ w, 0 < V w) (x : ℝ) :
    expPartition Ly (tiltedEntropyPotential V z) x =
      ∫ y in Icc 0 Ly, V (x,y)*Real.exp (z (x,y)) := by
  unfold expPartition marginal tiltedEntropyPotential
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    change Real.exp (z (x,y)+Real.log (V (x,y))) = V (x,y)*Real.exp (z (x,y))
    rw [Real.exp_add,Real.exp_log (hV (x,y))]
    ring)

/-- The calibrated flux of the constructed density is another constructed
normalised exponential density. The denominator is its actual variance
moment, not an independently chosen conditional expectation. -/
theorem expDensity_calibrated_flux (Ly : ℝ) (hLy : 0 < Ly) (q : ℝ → ℝ)
    (V z : ℝ × ℝ → ℝ) (hq : ∀ x, 0 < q x)
    (hV : Continuous V) (hVp : ∀ w, 0 < V w) (hz : Continuous z) (w : ℝ × ℝ) :
    V w*expDensity Ly q z w /
      ((∫ y in Icc 0 Ly, V (w.1,y)*expDensity Ly q z (w.1,y))/q w.1) =
      expDensity Ly q (tiltedEntropyPotential V z) w := by
  have hZn := ne_of_gt (expPartition_pos Ly hLy z hz w.1)
  have hTn := ne_of_gt (expPartition_pos Ly hLy (tiltedEntropyPotential V z)
    (tiltedEntropyPotential_continuous V z hV hVp hz) w.1)
  have hqn := ne_of_gt (hq w.1)
  have hnum : (∫ y in Icc 0 Ly, V (w.1,y)*expDensity Ly q z (w.1,y)) =
      q w.1*expPartition Ly (tiltedEntropyPotential V z) w.1/expPartition Ly z w.1 := by
    rw [expPartition_tilted Ly V z hVp]
    dsimp [expDensity]
    rw [← integral_const_mul,← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => by ring)
  rw [hnum]
  dsimp [expDensity,tiltedEntropyPotential]
  rw [Real.exp_add,Real.exp_log (hVp w)]
  field_simp [hZn,hTn,hqn]
  <;> ring

/-- Continuity of the actual calibrated flux on bounded finite-dimensional
parameter sets is a consequence, with no lower bound supplied for any
family of denominators. -/
theorem exponential_calibrated_flux_parameter_continuous {E : Type*}
    [TopologicalSpace E] [FirstCountableTopology E] [LocallyCompactSpace E]
    (Ly : ℝ) (hLy : 0 < Ly) (q : ℝ → ℝ) (V : ℝ × ℝ → ℝ)
    (Z : E → ℝ × ℝ → ℝ) (hq : Continuous q) (hqp : ∀ x, 0 < q x)
    (hV : Continuous V) (hVp : ∀ w, 0 < V w)
    (hZ : Continuous (fun w : E × (ℝ × ℝ) => Z w.1 w.2)) :
    Continuous (fun w : E × (ℝ × ℝ) => V w.2*expDensity Ly q (Z w.1) w.2 /
      ((∫ y in Icc 0 Ly, V (w.2.1,y)*expDensity Ly q (Z w.1) (w.2.1,y))/q w.2.1)) := by
  have ht : Continuous (fun w : E × (ℝ × ℝ) => tiltedEntropyPotential V (Z w.1) w.2) :=
    hZ.add ((hV.log (fun w => ne_of_gt (hVp w))).comp continuous_snd)
  have hc := expDensity_parameter_continuous Ly hLy q (fun e => tiltedEntropyPotential V (Z e)) hq ht
  convert hc using 1
  funext w
  exact expDensity_calibrated_flux Ly hLy q V (Z w.1) hqp hV hVp
    (hZ.comp (continuous_const.prodMk continuous_id)) w.2
end
end LSV
