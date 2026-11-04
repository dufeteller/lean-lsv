import LSV.ScalarClassicalProductJet
import LSV.ScalarCompactConvolutionRecovery

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- The coefficient-weighted law is exactly convolution of the recovered
continuous density, at EVERY time. No new flux or density is selected. -/
theorem uniformScalarLimit_flux_convolution (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (K : ScalarPeriodicKernel d.L) (t x : ℝ) (ht : t∈Icc 0 d.T) :
    d.smoothedFlux K t x=K.densityConvolution
      (fun y => d.a (t,y)*d.periodicScalarExtension (f 0) (t,y)) x := by
  have h := d.uniformScalarLimit_law_moment σ hσ (f 0) (hlim 0)
    (d.circleCoefficient t*K.circleTest x) t ht
  change _=(∫ z, d.circleCoefficient t z*K.circleTest x z ∂(d.weakLaw t : Measure UnitAddCircle)) at h
  change (∫ z, d.circleCoefficient t z*K.circleTest x z ∂(d.weakLaw t : Measure UnitAddCircle))=_
  rw [← h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hc : d.circleCoefficient t ((y/d.L : ℝ) : UnitAddCircle)=d.a (t,y) :=
    scalarCircleField_coe d.L d.hL d.a d.periodic_a t y
  simp only [ContinuousMap.mul_apply,K.circleTest_coe d.hL,hc]
  rw [d.periodicScalarExtension_eq_cell 0 σ (f 0) (hlim 0) t y ht hy]
  ring

/-- All derivatives of the smoothed flux are convolutions of the genuine
Leibniz jets of a times the SAME recovered density. -/
theorem uniformScalarLimit_flux_jet (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (K : ScalarPeriodicKernel d.L) (n : ℕ) (t x : ℝ) (ht : t∈Icc 0 d.T) :
    d.smoothedFlux (K.iterDerivative n) t x=K.densityConvolution
      (fun y => scalarProductJet d.a (fun k => d.periodicScalarExtension (f k)) n (t,y)) x := by
  let Q := fun k => d.periodicScalarExtension (f k)
  let P : ScalarPeriodicKernel d.L := ⟨fun y => d.a (t,y)*Q 0 (t,y),
    (d.smooth_a.comp (contDiff_const.prodMk contDiff_id)).mul
      (d.periodicScalarExtension_smooth_space f σ hlim 0 t),
    (d.periodic_a t).mul (d.periodicScalarExtension_periodic (f 0) t)⟩
  rw [d.uniformScalarLimit_flux_convolution f σ hσ hlim (K.iterDerivative n) t x ht]
  change (K.iterDerivative n).densityConvolution P.value x=_
  rw [K.iterated_convolution_smooth P d.hL n x,
    scalarProductJet_kernel d.L d.a d.smooth_a Q
      (d.periodicScalarExtension_hasDerivAt f σ hlim) P t rfl n]

/-- A quantitative bound on the fixed cylinder, uniform in space and time.
Its constant may depend on the fixed smooth coefficient and the jet order;
no uniformity over the OUTER approximation index is asserted here. -/
theorem uniformScalarLimit_flux_jet_error (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (n : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ δ (hδ : 0<δ), δ<d.L/2 →
      ∀ t∈Icc 0 d.T, ∀ x,
        |d.smoothedFlux ((scalarCompactKernel d.L δ d.hL hδ).iterDerivative n) t x-
          scalarProductJet d.a (fun k => d.periodicScalarExtension (f k)) n (t,x)|≤C*δ := by
  let Q := fun k => d.periodicScalarExtension (f k)
  have hc (k : ℕ) : Continuous (Q k) := d.periodicScalarExtension_continuous k σ (f k) (hlim k)
  have hp (k : ℕ) (t : ℝ) := d.periodicScalarExtension_periodic (f k) t
  have hd := d.periodicScalarExtension_hasDerivAt f σ hlim
  obtain ⟨C,hC,hb⟩ := periodic_cylinder_abs_bound d.T d.L d.hL
    (scalarProductJet d.a Q (n+1)) (scalarProductJet_continuous d.a d.smooth_a Q hc (n+1))
    (scalarProductJet_periodic d.L d.a d.smooth_a d.periodic_a Q hp (n+1))
  refine ⟨C,hC,?_⟩
  intro δ hδ hs t ht x
  let P : ScalarPeriodicKernel d.L := ⟨fun y => d.a (t,y)*Q 0 (t,y),
    (d.smooth_a.comp (contDiff_const.prodMk contDiff_id)).mul
      (d.periodicScalarExtension_smooth_space f σ hlim 0 t),
    (d.periodic_a t).mul (hp 0 t)⟩
  have he := scalarProductJet_kernel d.L d.a d.smooth_a Q hd P t rfl n
  have hLip : LipschitzWith ⟨C,hC⟩ (P.iterDerivative n).value := by
    rw [he]
    apply lipschitzWith_of_nnnorm_deriv_le
      (fun y => (scalarProductJet_hasDerivAt d.a d.smooth_a Q hd n t y).differentiableAt)
    intro y
    rw [(scalarProductJet_hasDerivAt d.a d.smooth_a Q hd n t y).deriv]
    exact_mod_cast hb t ht y
  rw [d.uniformScalarLimit_flux_jet f σ hσ hlim _ n t x ht]
  have h := (P.iterDerivative n).compact_densityConvolution_error d.hL ⟨C,hC⟩ hLip δ hδ hs x
  rwa [he] at h

end SmoothPeriodicScalarInput
end
end LSV
