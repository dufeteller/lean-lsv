import LSV.ActualEntropySourceConnection
import LSV.WeightedDistribution

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- All jointly smooth tests with the actual spatial periods are included.
No temporal boundary condition is needed for a spatial weak derivative. -/
def periodicSpaceTimeTests (Lx Ly : ℝ) : Submodule ℝ ((ℝ × (ℝ × ℝ)) → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ ∀ t, PeriodicXY (fun z => φ (t,z)) Lx Ly}
  zero_mem' := ⟨contDiff_const,fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,fun t =>
    ⟨fun y => ((hf.2 t).1 y).add ((hg.2 t).1 y),
     fun x => ((hf.2 t).2 x).add ((hg.2 t).2 x)⟩⟩
  smul_mem' c φ hφ := ⟨contDiff_const.smul hφ.1,fun t =>
    ⟨fun y => ((hφ.2 t).1 y).smul c,
     fun x => ((hφ.2 t).2 x).smul c⟩⟩


instance (Lx Ly : ℝ) : CoeFun (periodicSpaceTimeTests Lx Ly)
    (fun _ => ℝ × (ℝ × ℝ) → ℝ) := ⟨fun φ => φ.val⟩

def periodicTimeTestValue (Lx Ly : ℝ) :
    periodicSpaceTimeTests Lx Ly →ₗ[ℝ] ((ℝ × (ℝ × ℝ)) → ℝ) :=
  (periodicSpaceTimeTests Lx Ly).subtype

def periodicTimeTestDerivative (Lx Ly : ℝ) (v : ℝ × ℝ) :
    periodicSpaceTimeTests Lx Ly →ₗ[ℝ] ((ℝ × (ℝ × ℝ)) → ℝ) where
  toFun φ w := fderiv ℝ (φ : ℝ × (ℝ × ℝ) → ℝ) w (0,v)
  map_add' φ ψ := by
    funext w
    exact congrArg (fun A : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ => A (0,v))
      (fderiv_add (φ.property.1.differentiable (by simp) w)
        (ψ.property.1.differentiable (by simp) w))
  map_smul' c φ := by
    funext w
    simp only [RingHom.id_apply]
    exact congrArg (fun A : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ => A (0,v))
      (fderiv_const_smul (φ.property.1.differentiable (by simp) w) c)

theorem periodicTimeTest_smooth_slice {Lx Ly : ℝ} (φ : periodicSpaceTimeTests Lx Ly) (t : ℝ) :
    ContDiff ℝ ∞ (fun z => φ (t,z)) := φ.property.1.comp (contDiff_const.prodMk contDiff_id)

theorem periodicTimeTest_derivative_continuous {Lx Ly : ℝ}
    (φ : periodicSpaceTimeTests Lx Ly) (v : ℝ × ℝ) :
    Continuous (periodicTimeTestDerivative Lx Ly v φ) :=
  (smooth_spatialTimeDerivative (φ : ℝ × (ℝ × ℝ) → ℝ) φ.property.1 v).continuous

def activeRectMeasure (T Lx Ly : ℝ) : Measure (ℝ × (ℝ × ℝ)) :=
  (activeTimeMeasure T).prod (rectangleMeasure Lx Ly)

instance (T Lx Ly : ℝ) : IsFiniteMeasure (activeRectMeasure T Lx Ly) := by
  unfold activeRectMeasure; infer_instance

theorem active_rect_ae_cylinder (T Lx Ly : ℝ) :
    ∀ᵐ w ∂activeRectMeasure T Lx Ly, w ∈ Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly) := by
  have ht : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, w.1∈Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hz : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, w.2∈Icc 0 Lx ×ˢ Icc 0 Ly :=
    Measure.quasiMeasurePreserving_snd.ae (rectangleMeasure_ae_mem Lx Ly)
  exact (ht.and hz).mono (fun _ h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩)

theorem continuous_active_rect_bound (T Lx Ly : ℝ) (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    ∃ C : ℝ, 0≤C ∧ ∀ᵐ w ∂activeRectMeasure T Lx Ly, |F w|≤C := by
  obtain ⟨C,hC,hb⟩ := continuous_cylinder_bound T Lx Ly F hF
  exact ⟨C,hC,(active_rect_ae_cylinder T Lx Ly).mono (fun w hw => hb w hw)⟩

theorem periodicTimeTest_product_integrable (T Lx Ly : ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (hp : Integrable p (activeRectMeasure T Lx Ly)) (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    Integrable (fun w => p w*F w) (activeRectMeasure T Lx Ly) := by
  obtain ⟨C,_,hb⟩ := continuous_active_rect_bound T Lx Ly F hF
  exact hp.mul_bdd hF.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb)

theorem periodicTimeTest_weighted_memLp (T Lx Ly : ℝ)
    (c : ℝ × (ℝ × ℝ) → ℝ) (hc : Integrable c (activeRectMeasure T Lx Ly))
    (hc0 : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0≤c w) (φ : periodicSpaceTimeTests Lx Ly) :
    MemLp (φ : ℝ × (ℝ × ℝ) → ℝ) 2
      ((activeRectMeasure T Lx Ly).withDensity (fun w => ENNReal.ofReal (c w))) := by
  apply (memLp_two_iff_integrable_sq φ.property.1.continuous.aestronglyMeasurable).mpr
  apply (integrable_weighted_measure c _ hc.aemeasurable hc0).mpr
  exact periodicTimeTest_product_integrable T Lx Ly c hc _ (φ.property.1.continuous.pow 2)

/-- Genuine space-time weak derivative identity on the torus, tested against
EVERY smooth periodic test, not merely separated or finite Fourier tests. -/
def HasPeriodicSpaceTimeWeakDerivative (T Lx Ly : ℝ)
    (p D : ℝ × (ℝ × ℝ) → ℝ) (v : ℝ × ℝ) : Prop :=
  Integrable p (activeRectMeasure T Lx Ly) ∧ Integrable D (activeRectMeasure T Lx Ly) ∧
    ∀ φ : periodicSpaceTimeTests Lx Ly,
      (∫ w, D w*φ w ∂activeRectMeasure T Lx Ly)=
        -(∫ w, p w*periodicTimeTestDerivative Lx Ly v φ w ∂activeRectMeasure T Lx Ly)

/-- Space-time Riesz identification. The finite dual bound is explicit here;
actual approximation theorems must discharge it rather than postulate it. -/
theorem periodic_space_time_fisher_identification (T Lx Ly : ℝ)
    (p c : ℝ × (ℝ × ℝ) → ℝ) (v : ℝ × ℝ)
    (hp : Integrable p (activeRectMeasure T Lx Ly))
    (hc : Integrable c (activeRectMeasure T Lx Ly))
    (hc0 : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0≤c w)
    (hb : BddAbove (range (fun φ : periodicSpaceTimeTests Lx Ly =>
      -2*(∫ w, p w*periodicTimeTestDerivative Lx Ly v φ w ∂activeRectMeasure T Lx Ly)-
        (∫ w, c w*(φ w)^2 ∂activeRectMeasure T Lx Ly)))) :
    ∃ D : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D v ∧
      Integrable (fun w => (D w)^2/c w) (activeRectMeasure T Lx Ly) ∧
      (∀ w, c w=0 → D w=0) ∧
      (∫ w, (D w)^2/c w ∂activeRectMeasure T Lx Ly)=
        sSup (range (fun φ : periodicSpaceTimeTests Lx Ly =>
          -2*(∫ w, p w*periodicTimeTestDerivative Lx Ly v φ w ∂activeRectMeasure T Lx Ly)-
            (∫ w, c w*(φ w)^2 ∂activeRectMeasure T Lx Ly))) := by
  obtain ⟨D,hDi,hDe,hD,hzero,he⟩ := distributional_fisher_identification p c
    (periodicTimeTestValue Lx Ly) (periodicTimeTestDerivative Lx Ly v)
    hc.aemeasurable hc0 hc (periodicTimeTest_weighted_memLp T Lx Ly c hc hc0)
    (fun φ => periodicTimeTest_product_integrable T Lx Ly p hp _
      (periodicTimeTest_derivative_continuous φ v)) hb
  exact ⟨D,⟨hp,hDi,hD⟩,hDe,hzero,he⟩
end
end LSV
