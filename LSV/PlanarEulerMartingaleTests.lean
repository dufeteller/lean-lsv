import LSV.PlanarEulerCompensated
import LSV.PlanarNaturalPathFiltration
import LSV.PlanarGaussianIncrementMGF
import LSV.ScalarEulerMartingaleTests

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Restricting to the finite planar past is sufficient for measurability
in the actual coordinate filtration of the Gaussian chain. -/
theorem planar_prefix_stronglyMeasurable (n : ℕ) (f : (ℕ→ℝ×ℝ)→ℝ)
    (hf : Measurable f)
    (hp : ∀z,f (planarPastExtension n (frestrictLe n z))=f z) :
    StronglyMeasurable[piLE (X:=fun _ : ℕ=>ℝ×ℝ) n] f := by
  rw [piLE_eq_comap_frestrictLe]
  have hm := (hf.comp (planarPastExtension_measurable n)).comp
    (comap_measurable (frestrictLe (π:=fun _ : ℕ=>ℝ×ℝ) n))
  have he : (f ∘ planarPastExtension n) ∘ frestrictLe n=f := funext hp
  rw [he] at hm
  exact hm.stronglyMeasurable

/-- Interpolation before the final grid point of the prefix cannot depend
on any coordinates beyond that prefix. -/
theorem planarPolygonal_prefix (T : ℝ) (N n : ℕ) (h : ℝ) (hh : 0<h)
    (t : Icc (0:ℝ) T) (ht : t.1≤(n:ℝ)*h) (z : ℕ→ℝ×ℝ) :
    planarPolygonalPath T N h (planarPastExtension n (frestrictLe n z)) t=
      planarPolygonalPath T N h z t := by
  have hx : (fun k=>(planarPastExtension n (frestrictLe n z) k).1)=
      scalarPastExtension n (frestrictLe n (fun k=>(z k).1)) := by
    funext k
    by_cases hk : k≤n <;> simp [planarPastExtension,scalarPastExtension,hk,frestrictLe_apply]
  have hy : (fun k=>(planarPastExtension n (frestrictLe n z) k).2)=
      scalarPastExtension n (frestrictLe n (fun k=>(z k).2)) := by
    funext k
    by_cases hk : k≤n <;> simp [planarPastExtension,scalarPastExtension,hk,frestrictLe_apply]
  apply Prod.ext
  · change scalarPolygonal N h (fun k=>(planarPastExtension n (frestrictLe n z) k).1) t.1=
      scalarPolygonal N h (fun k=>(z k).1) t.1
    rw [hx]
    exact scalarPolygonal_prefix N n h hh t.1 ht _
  · change scalarPolygonal N h (fun k=>(planarPastExtension n (frestrictLe n z) k).2) t.1=
      scalarPolygonal N h (fun k=>(z k).2) t.1
    rw [hy]
    exact scalarPolygonal_prefix N n h hh t.1 ht _

theorem planarPolygonal_past_observable (T : ℝ) (N n : ℕ) (h : ℝ) (hh : 0<h)
    (s : ℝ) (hs : s≤(n:ℝ)*h) (F : C(Icc (0:ℝ) T,ℝ×ℝ)→ℝ)
    (hF : Measurable F) (hp : PlanarPathPast s F) :
    StronglyMeasurable[piLE (X:=fun _ : ℕ=>ℝ×ℝ) n]
      (fun z=>F (planarPolygonalPath T N h z)) := by
  apply planar_prefix_stronglyMeasurable n _
    (hF.comp (planarPolygonalPath_continuous T N h).measurable)
  intro z
  apply hp
  intro u hu
  exact planarPolygonal_prefix T N n h hh u (hu.trans hs) z

namespace PlanarCoefficientField

/-- Every compensated projection and all three entries of the quadratic
compensator satisfy the tested martingale identities for the same Euler law.
The past observable is measured strictly no later than the earlier grid time;
there is no anticipative interpolation and no moment assumption on Z_0. -/
theorem euler_martingale_path_tests (d : PlanarCoefficientField)
    (ε K h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (T : ℝ) (N m n : ℕ) (hmn : m≤n) (s : ℝ) (hs : s≤(m:ℝ)*h)
    (F : C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ) (hp : PlanarPathPast s F) :
    (∀v : ℝ×ℝ,(∫z,F (planarPolygonalPath T N h z)*
      (d.eulerCompensated h v n z-d.eulerCompensated h v m z)
      ∂(d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ)))=0) ∧
    (∀v : ℝ×ℝ,(∫z,F (planarPolygonalPath T N h z)*
      (d.eulerSquareCompensated h v n z-d.eulerSquareCompensated h v m z)
      ∂(d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ)))=0) ∧
    (∫z,F (planarPolygonalPath T N h z)*
      (d.eulerCrossCompensated h n z-d.eulerCrossCompensated h m z)
      ∂(d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ)))=0 := by
  have hF:=planarPolygonal_past_observable T N m h hh s hs F F.continuous.measurable hp
  have hb (z : ℕ→ℝ×ℝ) : |F (planarPolygonalPath T N h z)|≤‖F‖ := F.norm_coe_le_norm _
  obtain ⟨hM,hQ,hCross⟩:=d.euler_covariance_martingales ε K h hε hK hh hbc hell μ₀
  exact ⟨fun v=>martingale_integral_mul_past _ _ _ (hM v) m n hmn _ hF ‖F‖ hb,
    fun v=>martingale_integral_mul_past _ _ _ (hQ v) m n hmn _ hF ‖F‖ hb,
    martingale_integral_mul_past _ _ _ hCross m n hmn _ hF ‖F‖ hb⟩

end PlanarCoefficientField
end
end LSV
