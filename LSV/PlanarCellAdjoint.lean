import LSV.PlanarCellC3
import LSV.SpatialGaussianLocalizedC3Bounds

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

private theorem frozenProduct_cell_average_jet
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (p : (ℝ × ℝ) → ℝ) (hp : ContDiff ℝ 3 p) (K B : ℝ)
    (hb : ∀ᵐ s ∂(volume : Measure ℝ), ContDiff ℝ 3 (fun x => f (s,x)) ∧
      ∀j x, SpatialC1BoundAt (spatialTestJet (fun y => f (s,y)) j) x K)
    (hpj : ∀j x, SpatialC1BoundAt (spatialTestJet p j) x B)
    (t h : ℝ) (hh : 0 < h) (j : Fin 6) (x : ℝ × ℝ) :
    IntegrableOn (fun s => spatialTestJet (fun y => f (s,y)*p y) j x) (Ioc t (t+h)) ∧
    (∫s in Ioc t (t+h), spatialTestJet (fun y => f (s,y)*p y) j x) =
      h*spatialTestJet (fun y => (planarCellIntegral f t h y/h)*p y) j x := by
  let g : ℝ × (ℝ × ℝ) → ℝ := fun w => f w*p w.2
  have hg : Measurable g := hf.mul (hp.continuous.measurable.comp measurable_snd)
  have hgb : ∀ᵐ s ∂(volume : Measure ℝ), ContDiff ℝ 3 (fun x => g (s,x)) ∧
      ∀j x, SpatialC1BoundAt (spatialTestJet (fun y => g (s,y)) j) x (8*K*B) :=
    hb.mono (fun s hs => ⟨hs.1.mul hp, fun j z => spatialTestJet_product_C1_bound _ _
      (hs.1.of_le (by norm_num)) (hp.of_le (by norm_num)) z K B
      (fun i => hs.2 i z) (fun i => hpj i z) j⟩)
  let μ := (volume : Measure ℝ).restrict (Ioc t (t+h))
  have hm (z : ℝ × ℝ) : AEStronglyMeasurable (fun s => g (s,z)) μ :=
    (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hgb' : ∀ᵐ s ∂μ, ContDiff ℝ 3 (fun x => g (s,x)) ∧
      ∀j x, SpatialC1BoundAt (spatialTestJet (fun y => g (s,y)) j) x (8*K*B) :=
    ae_restrict_of_ae hgb
  have hmi := spatialTestJet_time_aestronglyMeasurable μ (fun s y => g (s,y)) hm
    (hgb'.mono (fun s hs => hs.1)) j x
  refine ⟨(integrable_const (8*K*B)).mono' hmi (hgb'.mono (fun s hs => (hs.2 j x).value_bound)), ?_⟩
  have he : (fun y => planarCellIntegral g t h y/h) =
      (fun y => (planarCellIntegral f t h y/h)*p y) := by
    funext y
    change (∫s, f (s,y)*p y ∂μ)/h = (∫s, f (s,y) ∂μ)/h*p y
    rw [integral_mul_const]
    ring
  have haj := (planarCellAverage_contDiff_three g hg (8*K*B) hgb t h hh).2.1 j x
  rw [he] at haj
  change _ = (∫s, spatialTestJet (fun y => g (s,y)) j x ∂μ)/h at haj
  exact (div_eq_iff hh.ne').mp haj.symm |>.trans (mul_comm _ _)

namespace PlanarCoefficientField

/-- Integrating the forward operator on a time cell with its density held
fixed agrees with applying the adjoint of the cell-averaged coefficients.
The derivatives act on the products with that same frozen density. -/
theorem cell_integral_adjoint_eq (F : PlanarCoefficientField)
    (p : (ℝ × ℝ) → ℝ) (hp : ContDiff ℝ 3 p) (K B : ℝ)
    (hb : ∀ᵐ s ∂(volume : Measure ℝ),
      (∀i : Fin 2, ContDiff ℝ 3 (fun x => F.drift i (s,x)) ∧
        ∀j x, SpatialC1BoundAt (spatialTestJet (fun y => F.drift i (s,y)) j) x K) ∧
      (∀i : Fin 3, ContDiff ℝ 3 (fun x => F.covariance i (s,x)) ∧
        ∀j x, SpatialC1BoundAt (spatialTestJet (fun y => F.covariance i (s,y)) j) x K))
    (hpj : ∀j x, SpatialC1BoundAt (spatialTestJet p j) x B)
    (t h : ℝ) (hh : 0 < h) (x : ℝ × ℝ) :
    (∫s in Ioc t (t+h), spatialAdjointDensity
      (fun i y => F.drift i (s,y)) (fun i y => F.covariance i (s,y)) p x) =
      h*spatialAdjointDensity (F.eulerAveragedDrift t h) (F.eulerAveragedCovariance t h) p x := by
  let μ := (volume : Measure ℝ).restrict (Ioc t (t+h))
  let U (i : Fin 2) (j : Fin 6) (s : ℝ) := spatialTestJet (fun y => F.drift i (s,y)*p y) j x
  let V (i : Fin 3) (j : Fin 6) (s : ℝ) := spatialTestJet (fun y => F.covariance i (s,y)*p y) j x
  have hu (i : Fin 2) (j : Fin 6) := frozenProduct_cell_average_jet
    (F.drift i) (F.drift_measurable i) p hp K B (hb.mono (fun s hs => hs.1 i)) hpj t h hh j x
  have hv (i : Fin 3) (j : Fin 6) := frozenProduct_cell_average_jet
    (F.covariance i) (F.covariance_measurable i) p hp K B (hb.mono (fun s hs => hs.2 i)) hpj t h hh j x
  have hui (i : Fin 2) (j : Fin 6) : Integrable (U i j) μ := (hu i j).1
  have hvi (i : Fin 3) (j : Fin 6) : Integrable (V i j) μ := (hv i j).1
  have hU (i : Fin 2) (j : Fin 6) : (∫s, U i j s ∂μ) =
      h*spatialTestJet (fun y => F.eulerAveragedDrift t h i y*p y) j x := (hu i j).2
  have hV (i : Fin 3) (j : Fin 6) : (∫s, V i j s ∂μ) =
      h*spatialTestJet (fun y => F.eulerAveragedCovariance t h i y*p y) j x := (hv i j).2
  let A : ℝ → ℝ := -U 0 1 - U 1 2
  let D : ℝ → ℝ := fun s => V 0 3 s/2
  let E : ℝ → ℝ := fun s => V 2 5 s/2
  have hAi : Integrable A μ := (hui 0 1).neg.sub (hui 1 2)
  have hDi : Integrable D μ := (hvi 0 3).div_const 2
  have hEi : Integrable E μ := (hvi 2 5).div_const 2
  change (∫s, ((A+D)+V 1 4+E) s ∂μ) = _
  have h₁ : (∫s, (A+D+V 1 4+E) s ∂μ) =
      (∫s, (A+D+V 1 4) s ∂μ)+(∫s, E s ∂μ) :=
    integral_add ((hAi.add hDi).add (hvi 1 4)) hEi
  have h₂ : (∫s, (A+D+V 1 4) s ∂μ) =
      (∫s, (A+D) s ∂μ)+(∫s, V 1 4 s ∂μ) :=
    integral_add (hAi.add hDi) (hvi 1 4)
  have h₃ : (∫s, (A+D) s ∂μ) = (∫s, A s ∂μ)+(∫s, D s ∂μ) := integral_add hAi hDi
  rw [h₁,h₂,h₃]
  change (∫s, (-U 0 1-U 1 2) s ∂μ)+(∫s,V 0 3 s/2 ∂μ)+(∫s,V 1 4 s ∂μ)+
    (∫s,V 2 5 s/2 ∂μ) = _
  have h₄ : (∫s, (-U 0 1-U 1 2) s ∂μ) = -(∫s, U 0 1 s ∂μ)-(∫s, U 1 2 s ∂μ) :=
    (integral_sub (hui 0 1).neg (hui 1 2)).trans (by
      rw [show (∫s, (-U 0 1) s ∂μ) = -(∫s,U 0 1 s ∂μ) from integral_neg _])
  rw [h₄]
  simp only [integral_div,hU,hV]
  change _ = h * (-spatialTestJet (fun y => F.eulerAveragedDrift t h 0 y*p y) 1 x -
    spatialTestJet (fun y => F.eulerAveragedDrift t h 1 y*p y) 2 x +
    spatialTestJet (fun y => F.eulerAveragedCovariance t h 0 y*p y) 3 x/2 +
    spatialTestJet (fun y => F.eulerAveragedCovariance t h 1 y*p y) 4 x +
    spatialTestJet (fun y => F.eulerAveragedCovariance t h 2 y*p y) 5 x/2)
  ring

end PlanarCoefficientField
end
end LSV
