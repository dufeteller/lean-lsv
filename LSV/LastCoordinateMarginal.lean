import LSV.FactorMarginalStrongLimit

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Integrate out the first spatial coordinate, keeping time and the last one. -/
def lastCoordinateMarginal (μx : Measure ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (ty : ℝ × ℝ) : ℝ := ∫ x, p (ty.1,(x,ty.2)) ∂μx

theorem lastCoordinate_reassociation (μt μx μy : Measure ℝ)
    [SFinite μt] [SFinite μx] [SFinite μy] :
    MeasurePreserving (fun w : (ℝ × ℝ) × ℝ => (w.1.1,(w.2,w.1.2)))
      ((μt.prod μy).prod μx) (μt.prod (μx.prod μy)) := by
  exact ((MeasurePreserving.id μt).prod (Measure.measurePreserving_swap (μ := μy) (ν := μx))).comp
    (measurePreserving_prodAssoc μt μy μx)

theorem lastCoordinateMarginal_integrable (μt μx μy : Measure ℝ)
    [SFinite μt] [SFinite μx] [SFinite μy]
    (p : ℝ × (ℝ × ℝ) → ℝ) (hp : Integrable p (μt.prod (μx.prod μy))) :
    Integrable (lastCoordinateMarginal μx p) (μt.prod μy) :=
  ((lastCoordinate_reassociation μt μx μy).integrable_comp_of_integrable hp).integral_prod_left

theorem lastCoordinateMarginal_nonnegative (μt μx μy : Measure ℝ)
    [SFinite μt] [SFinite μx] [SFinite μy]
    (p : ℝ × (ℝ × ℝ) → ℝ) (hp : ∀ᵐ w ∂μt.prod (μx.prod μy), 0≤p w) :
    ∀ᵐ ty ∂μt.prod μy, 0≤lastCoordinateMarginal μx p ty := by
  have hh := (lastCoordinate_reassociation μt μx μy).quasiMeasurePreserving.ae hp
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with ty hty
  exact integral_nonneg_of_ae hty

theorem lastCoordinateMarginal_integral (μt μx μy : Measure ℝ)
    [SFinite μt] [SFinite μx] [SFinite μy]
    (p : ℝ × (ℝ × ℝ) → ℝ) (hp : Integrable p (μt.prod (μx.prod μy))) :
    (∫ ty, lastCoordinateMarginal μx p ty ∂μt.prod μy)=
      ∫ w, p w ∂μt.prod (μx.prod μy) := by
  have hm := lastCoordinate_reassociation μt μx μy
  exact (integral_prod _ (hm.integrable_comp_of_integrable hp)).symm.trans (hm.integral_comp ((MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm)).measurableEmbedding p)

/-- The scalar density is obtained along the SAME strong subsequence. -/
theorem lastCoordinateMarginal_L1_contraction (μt μx μy : Measure ℝ)
    [SFinite μt] [SFinite μx] [SFinite μy]
    (p r : ℝ × (ℝ × ℝ) → ℝ)
    (hp : Integrable p (μt.prod (μx.prod μy)))
    (hr : Integrable r (μt.prod (μx.prod μy))) :
    (∫ ty, |lastCoordinateMarginal μx p ty-lastCoordinateMarginal μx r ty| ∂μt.prod μy) ≤
      ∫ w, |p w-r w| ∂μt.prod (μx.prod μy) := by
  have hm := lastCoordinate_reassociation μt μx μy
  have hb := marginal_L1_contraction
    (fun w : (ℝ × ℝ) × ℝ => p (w.1.1,(w.2,w.1.2)))
    (fun w : (ℝ × ℝ) × ℝ => r (w.1.1,(w.2,w.1.2)))
    (hm.integrable_comp_of_integrable hp) (hm.integrable_comp_of_integrable hr)
  exact hb.trans_eq (hm.integral_comp ((MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm)).measurableEmbedding (fun w => |p w-r w|))

/-- Testwise spatial Fubini, including the integrability needed for swapping. -/
theorem lastCoordinateMarginal_test_integral (μt μx μy : Measure ℝ)
    [SFinite μt] [SFinite μx] [SFinite μy]
    (p : ℝ × (ℝ × ℝ) → ℝ)
    (F : ℝ × ℝ → ℝ)
    (hF : Integrable (fun w => p w*F (w.1,w.2.2)) (μt.prod (μx.prod μy))) :
    (∫ ty, lastCoordinateMarginal μx p ty*F ty ∂μt.prod μy)=
      ∫ w, p w*F (w.1,w.2.2) ∂μt.prod (μx.prod μy) := by
  have he := lastCoordinateMarginal_integral μt μx μy
    (fun w => p w*F (w.1,w.2.2)) hF
  simpa only [lastCoordinateMarginal,integral_mul_const] using he

end
end LSV
