import LSV.PlanarGaussianCovarianceMartingales
import LSV.PlanarEulerCharacteristics

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace PlanarCoefficientField

def eulerDriftSum (d : PlanarCoefficientField) (h : ℝ) (i : Fin 2)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  ∑k∈Finset.range n,planarCellIntegral (d.drift i) ((k:ℝ)*h) h (z k)

def eulerCovarianceSum (d : PlanarCoefficientField) (h : ℝ) (i : Fin 3)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  ∑k∈Finset.range n,planarCellIntegral (d.covariance i) ((k:ℝ)*h) h (z k)

/-- Compensated displacement, anchored at zero even when Z_0 has no moment. -/
def eulerCompensated (d : PlanarCoefficientField) (h : ℝ) (v : ℝ×ℝ)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  planarGaussianCompensated (fun k=>d.eulerStep ((k:ℝ)*h) h) v n z

def eulerProjectedCovarianceSum (d : PlanarCoefficientField) (h : ℝ) (v : ℝ×ℝ)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  v.1^2*d.eulerCovarianceSum h 0 n z+2*v.1*v.2*d.eulerCovarianceSum h 1 n z+
    v.2^2*d.eulerCovarianceSum h 2 n z

def eulerSquareCompensated (d : PlanarCoefficientField) (h : ℝ) (v : ℝ×ℝ)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  (d.eulerCompensated h v n z)^2-d.eulerProjectedCovarianceSum h v n z

def eulerCrossCompensated (d : PlanarCoefficientField) (h : ℝ)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  d.eulerCompensated h (1,0) n z*d.eulerCompensated h (0,1) n z-d.eulerCovarianceSum h 1 n z

theorem eulerCompensated_eq_displacement (d : PlanarCoefficientField)
    (h : ℝ) (v : ℝ×ℝ) (n : ℕ) (z : ℕ→ℝ×ℝ) :
    d.eulerCompensated h v n z=
      v.1*((z n).1-(z 0).1-d.eulerDriftSum h 0 n z)+
        v.2*((z n).2-(z 0).2-d.eulerDriftSum h 1 n z) := by
  have he (k : ℕ):planarGaussianInnovation (fun k=>d.eulerStep ((k:ℝ)*h) h) v k z=
      v.1*(((z (k+1)).1-(z k).1)-planarCellIntegral (d.drift 0) ((k:ℝ)*h) h (z k))+
      v.2*(((z (k+1)).2-(z k).2)-planarCellIntegral (d.drift 1) ((k:ℝ)*h) h (z k)):=by
    simp only [planarGaussianInnovation,PlanarGaussianStep.centeredProjection,eulerStep]
    ring
  unfold eulerCompensated planarGaussianCompensated
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have hx : (∑k∈Finset.range n,(((z (k+1)).1-(z k).1)-
      planarCellIntegral (d.drift 0) ((k:ℝ)*h) h (z k)))=
      (z n).1-(z 0).1-d.eulerDriftSum h 0 n z:=by
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun k=>(z k).1)]
    rfl
  have hy : (∑k∈Finset.range n,(((z (k+1)).2-(z k).2)-
      planarCellIntegral (d.drift 1) ((k:ℝ)*h) h (z k)))=
      (z n).2-(z 0).2-d.eulerDriftSum h 1 n z:=by
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun k=>(z k).2)]
    rfl
  rw [hx,hy]

/-- The projected bracket uses the covariance integrated on each cell;
no time sampling or average of a matrix square root is substituted. -/
theorem eulerStep_projectedVariance (d : PlanarCoefficientField)
    (t h ε K : ℝ) (hh : 0<h) (hε : 0<ε)
    (hbc : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) (v z : ℝ×ℝ) :
    (d.eulerStep t h).projectedVariance v z=
      v.1^2*planarCellIntegral (d.covariance 0) t h z+
      2*v.1*v.2*planarCellIntegral (d.covariance 1) t h z+
      v.2^2*planarCellIntegral (d.covariance 2) t h z := by
  have hi (i : Fin 3):=planarCellIntegral_slice_integrable _ (d.covariance_measurable i)
    t h K (hbc.mono (fun s hs=>hs i)) z
  have hf:=d.eulerStep_factorization t h ε hh hε z hi (hell.mono (fun s hs=>hs z))
  calc
    _=v.1^2*((d.eulerStep t h).lowerXX z)^2+
      2*v.1*v.2*((d.eulerStep t h).lowerXX z*(d.eulerStep t h).lowerYX z)+
      v.2^2*(((d.eulerStep t h).lowerYX z)^2+((d.eulerStep t h).lowerYY z)^2):=by
        unfold PlanarGaussianStep.projectedVariance
        ring
    _=_:=by rw [hf.1,hf.2.1,hf.2.2]

theorem eulerBracket_eq_cell_covariance (d : PlanarCoefficientField)
    (ε K h : ℝ) (hε : 0<ε) (hh : 0<h)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) (v : ℝ×ℝ) (n : ℕ) (z : ℕ→ℝ×ℝ) :
    planarGaussianBracket (fun k=>d.eulerStep ((k:ℝ)*h) h) v n z=
      d.eulerProjectedCovarianceSum h v n z := by
  unfold planarGaussianBracket eulerProjectedCovarianceSum eulerCovarianceSum
  simp_rw [d.eulerStep_projectedVariance _ h ε K hh hε
    (hbc.filter_mono ae_restrict_le) (hell.filter_mono ae_restrict_le)]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]

theorem eulerCrossBracket_eq_cell_covariance (d : PlanarCoefficientField)
    (ε K h : ℝ) (hε : 0<ε) (hh : 0<h)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) (n : ℕ) (z : ℕ→ℝ×ℝ) :
    planarGaussianCrossBracket (fun k=>d.eulerStep ((k:ℝ)*h) h) n z=
      d.eulerCovarianceSum h 1 n z := by
  apply Finset.sum_congr rfl
  intro k _
  have hi (i : Fin 3):=planarCellIntegral_slice_integrable _ (d.covariance_measurable i)
    ((k:ℝ)*h) h K ((hbc.filter_mono ae_restrict_le).mono (fun s hs=>hs i)) (z k)
  exact (d.eulerStep_factorization ((k:ℝ)*h) h ε hh hε (z k) hi
    ((hell.filter_mono ae_restrict_le).mono (fun s hs=>hs (z k)))).2.1

/-- All five discrete martingale identities for the actual Borel Euler
field and arbitrary initial probability. Uniform bounds are used only on
the covariance to establish moments of the compensated increments. -/
theorem euler_covariance_martingales (d : PlanarCoefficientField)
    (ε K h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) (μ₀ : ProbabilityMeasure (ℝ×ℝ)) :
    (∀v : ℝ×ℝ,Martingale (d.eulerCompensated h v) (piLE (X:=fun _ : ℕ=>ℝ×ℝ))
      (d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ))) ∧
    (∀v : ℝ×ℝ,Martingale (d.eulerSquareCompensated h v) (piLE (X:=fun _ : ℕ=>ℝ×ℝ))
      (d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ))) ∧
    Martingale (d.eulerCrossCompensated h) (piLE (X:=fun _ : ℕ=>ℝ×ℝ))
      (d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ)) := by
  have ha (k : ℕ) (z : ℝ×ℝ):=
    d.eulerStep_amplitude_squared_bound ((k:ℝ)*h) h ε K hh hε
      (hbc.filter_mono ae_restrict_le) (hell.filter_mono ae_restrict_le) z
  have hm:=planarGaussian_covariance_martingales
    (fun k=>d.eulerStep ((k:ℝ)*h) h) μ₀ (fun _=>h*K) (fun _=>mul_nonneg hh.le hK) ha
  refine ⟨hm.1,?_,?_⟩
  · intro v
    have he : planarGaussianSquareCompensated (fun k=>d.eulerStep ((k:ℝ)*h) h) v=
        d.eulerSquareCompensated h v:=by
      funext n z
      unfold planarGaussianSquareCompensated eulerSquareCompensated
      rw [d.eulerBracket_eq_cell_covariance ε K h hε hh hbc hell]
      rfl
    rw [←he]
    exact hm.2.1 v
  · have he : planarGaussianCrossCompensated (fun k=>d.eulerStep ((k:ℝ)*h) h)=
        d.eulerCrossCompensated h:=by
      funext n z
      unfold planarGaussianCrossCompensated eulerCrossCompensated
      rw [d.eulerCrossBracket_eq_cell_covariance ε K h hε hh hbc hell]
      rfl
    rw [←he]
    exact hm.2.2

end PlanarCoefficientField
end
end LSV
