import LSV.OriginalScalarWeakFamily
import LSV.ScalarAllMixedOrders

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- For every original approximation index, all spatial weak derivatives of
the actual q_n are constructed coherently in L2. Their weak time derivatives
are also in L2 and equal the differentiated scalar generator.

Only the original coefficients, horizon and initial law are inputs. Smooth
derivatives of a_n and r_n are consequences of their construction; no new
regularity of the original Borel-in-time a is assumed. The bounds here may
depend on n and on the derivative order. No classical positive curve or
uniform score bound is claimed by this fixed-torus result. -/
theorem scalarDensity_all_orders_parabolic (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let q := d.scalarDensity hT n lam hlam μ₀
    let a := (d.scalarWeakInput hT n lam hlam μ₀).a
    let L := 2*driftTorusRadius n
    ∃ f : ℕ → ℝ × ℝ → ℝ,
      f 0=q ∧
      (∀ k, HasScalarPeriodicWeakDerivative d.T L (f k) (f (k+1))) ∧
      (∀ k, Integrable (fun tx => (f k tx)^2) (activePriceMeasure d.T L)) ∧
      (∀ k, HasScalarPeriodicWeakTimeDerivative d.T L (f k) (scalarJetTimeRhs a f k)) ∧
      (∀ k, Integrable (fun tx => (scalarJetTimeRhs a f k tx)^2) (activePriceMeasure d.T L)) :=
  (d.scalarWeakInput hT n lam hlam μ₀).weakDensity_all_orders_parabolic

/-- Every finite sequence of time and space weak derivatives is constructed
for the same original q_n and belongs to L2. Smoothness is used only for the
already mollified coefficient, never assumed for the original time sections.
This closes the fixed-torus weak regularity bootstrap; construction of a
classical positive representative remains a separate obligation. -/
theorem scalarDensity_all_mixed_orders (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let q := d.scalarDensity hT n lam hlam μ₀
    let L := 2*driftTorusRadius n
    ∃ F : List ScalarWeakDirection → ℝ × ℝ → ℝ,
      F []=q ∧
      (∀ i w, HasScalarDirectionalWeakDerivative d.T L i (F w) (F (i::w))) ∧
      (∀ w, Integrable (fun tx => (F w tx)^2) (activePriceMeasure d.T L)) :=
  (d.scalarWeakInput hT n lam hlam μ₀).weakDensity_all_mixed_orders

end OriginalLSVCoefficientValues
end
end LSV
