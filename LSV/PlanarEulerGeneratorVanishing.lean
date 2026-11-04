import LSV.PlanarEulerGeneratorConsistency
import LSV.PlanarGaussianTestMartingale
import LSV.PlanarGeneratorTestBounds

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- The genuine smooth-test generator residual tends to zero under the
actual Euler path laws. The proof uses the constructed Gaussian chain,
Taylor's theorem, and spatial freezing consistency; no Itô formula or
martingale problem for the limiting law is assumed. -/
theorem euler_generator_past_observations_vanish (d : PlanarCoefficientField)
    (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K) (hT : 0<T) (L₀ : ℝ≥0)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hLd : ∀ᵐs∂volume,∀i,LipschitzWith L₀ (fun z=>d.drift i (s,z)))
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hLc : ∀ᵐs∂volume,∀i,LipschitzWith L₀ (fun z=>d.covariance i (s,z)))
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (s t : Icc (0:ℝ) T) (hst : s≤t)
    (F : C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ) (hpast : PlanarPathPast s F) :
    Tendsto (fun n=>∫f,F f*(d.pathGeneratorCompensated φ T hT.le t f-
      d.pathGeneratorCompensated φ T hT.le s f)
      ∂(d.eulerContinuousLaw T (n+1) (planarEulerMesh T n) μ₀:
        Measure C(Icc (0:ℝ) T,ℝ×ℝ))) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := hφ.continuous.bounded_above_of_compact_support hcφ
  obtain ⟨J,hJ⟩ := hφ.lipschitzWith_of_hasCompactSupport hcφ (by simp)
  obtain ⟨B,hB,L,hg⟩ := d.generator_compact_test_bounds_lipschitz K hK L₀ hbd hLd hbc hLc φ hφ hcφ
  have hbg := hg.mono (fun u hu => hu.1)
  have hLg := hg.mono (fun u hu => hu.2)
  obtain ⟨C,hC,herr⟩ := d.euler_generator_compensated_consistency ε K T hε hK hT
    hbd hbc hell φ hφ J hJ B hB L hbg hLg
  obtain ⟨Bjet,hBjet,hjets⟩ := hcφ.exists_bound_iteratedFDeriv hφ 3
  let E := fun n => C*((planarEulerMesh T n)^2+(planarEulerMesh T n)^4)
  let R := fun n => Real.sqrt (Real.sqrt (E n))
  let Q := fun n => planarEulerGeneratorBudget K T Bjet Bjet (planarEulerMesh T n)
  have hE (n : ℕ) : 0≤E n := by dsimp [E]; positivity
  have hE0 : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (((planarEulerMesh_tendsto_zero T).pow 2).add
      ((planarEulerMesh_tendsto_zero T).pow 4)).const_mul C
  have hR0 : Tendsto R atTop (𝓝 0) := by simpa [R] using hE0.sqrt.sqrt
  have hQ0 : Tendsto Q atTop (𝓝 0) :=
    planarEulerGeneratorBudget_tendsto K T Bjet Bjet _ (planarEulerMesh_tendsto_zero T)
  have hMC (u) := d.pathGeneratorCompensated_continuous φ hφ B L hbg hLg T hT.le u
  have hbM (u f) : |d.pathGeneratorCompensated φ T hT.le u f|≤2*A+T*B :=
    d.pathGeneratorCompensated_bound φ A B hB hA hbg T hT.le u f
  have hbound (n : ℕ) :
      |∫f,F f*(d.pathGeneratorCompensated φ T hT.le t f-d.pathGeneratorCompensated φ T hT.le s f)
        ∂(d.eulerContinuousLaw T (n+1) (planarEulerMesh T n) μ₀:
          Measure C(Icc (0:ℝ) T,ℝ×ℝ))|≤2*‖F‖*(R n+Q n) := by
    let h:=planarEulerMesh T n
    let j:=fun u : Icc (0:ℝ) T => planarEulerRightIndex T n u
    let poly:=planarPolygonalPath T (n+1) h
    let μ:Measure (ℕ→ℝ×ℝ):=(d.eulerTrajectoryLaw h μ₀:Measure _)
    let ds:=fun k : ℕ => d.eulerStep ((k:ℝ)*h) h
    let X:=fun u : Icc (0:ℝ) T => fun z => d.pathGeneratorCompensated φ T hT.le u (poly z)
    let D:=fun u : Icc (0:ℝ) T => d.eulerGeneratorCompensated φ h (j u)
    let Y:=fun u : Icc (0:ℝ) T => planarGaussianTestCompensated ds φ (j u)
    have hh:0<h:=planarEulerMesh_pos T hT n
    have hp:Measurable poly:=(planarPolygonalPath_continuous T (n+1) h).measurable
    have hXm (u) : Measurable (X u) := (hMC u).measurable.comp hp
    have hDm (u) : Measurable (D u) := d.eulerGeneratorCompensated_measurable φ hφ h (j u)
    have hXi (u) : Integrable (X u) μ := (integrable_const (2*A+T*B)).mono'
      (hXm u).aestronglyMeasurable (ae_of_all _ (fun z => hbM u (poly z)))
    have hYi (u) : Integrable (Y u) μ := planarGaussianTestCompensated_integrable
      ds μ₀ φ hφ.continuous.measurable A hA (j u)
    have hpoint (u : Icc (0:ℝ) T) (z : ℕ→ℝ×ℝ) : |D u z-Y u z|≤Q n := by
      have he : D u z-Y u z = ∑k∈Finset.range (j u),
          ((∫y,φ y ∂(d.eulerStep ((k:ℝ)*h) h).kernel (z k))-φ (z k)-
            planarCellIntegral (d.generator φ) ((k:ℝ)*h) h (z k)) := by
        dsimp only [D,Y,eulerGeneratorCompensated]
        rw [planarGaussianTestCompensated_eq]
        dsimp only [planarFrozenCoefficientSum,planarGaussianTestMean,ds]
        simp only [Finset.sum_sub_distrib]
        ring
      rw [he]
      exact d.eulerStep_generator_defect_sum ε K T h hε hK hh
        (by
          have hhT : ((n:ℝ)+1)*h=T := by
            simpa only [Nat.cast_add, Nat.cast_one] using planarEulerMesh_covers T n
          nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) hh.le])
        hbd hbc hell φ hφ hcφ Bjet Bjet (hjets 2 (by omega)) (hjets 3 le_rfl)
        (j u) (planarEulerRightTime T hT n u).property.2 z
    have he (u : Icc (0:ℝ) T) : (∫z,|X u z-Y u z| ∂μ)≤R n+Q n := by
      have hx := fourth_error_lower_moments μ (fun z => X u z-D u z)
        ((hXm u).sub (hDm u)) (E n) (hE n) (herr μ₀ n u)
      have hDi : Integrable (D u) μ := by
        have hi := (hXi u).sub (hx.1.integrable (by norm_num))
        convert hi using 1
        ext z
        simp only [Pi.sub_apply]
        ring
      have hDY : Integrable (fun z => D u z-Y u z) μ := hDi.sub (hYi u)
      have hdy : (∫z,|D u z-Y u z| ∂μ)≤Q n := by
        have hh' := integral_mono hDY.abs (integrable_const (Q n)) (hpoint u)
        simpa only [integral_const,probReal_univ,one_smul] using hh'
      have hxd : Integrable (fun z => |X u z-D u z|) μ :=
        (hx.1.integrable (by norm_num)).abs
      have hsum : Integrable (fun z => |X u z-D u z|+|D u z-Y u z|) μ := hxd.add hDY.abs
      have hb := integral_mono ((hXi u).sub (hYi u)).abs hsum
        (fun z => abs_sub_le (X u z) (D u z) (Y u z))
      rw [integral_add hxd hDY.abs] at hb
      exact hb.trans (add_le_add hx.2.2 hdy)
    have hF : StronglyMeasurable[piLE (X:=fun _ : ℕ=>ℝ×ℝ) (j s)]
        (fun z=>F (poly z)) := planarPolygonal_past_observable T (n+1) (j s) h hh
          s (planarEulerRightIndex_bounds T hT n s).2.1 F F.continuous.measurable hpast
    have hjst : j s≤j t := Nat.ceil_mono (div_le_div_of_nonneg_right hst hh.le)
    have hz : (∫z,F (poly z)*(Y t z-Y s z) ∂μ)=0 :=
      martingale_integral_mul_past μ _ _
        (planarGaussianTestCompensated_martingale ds μ₀ φ hφ.continuous.measurable A hA)
        (j s) (j t) hjst _ hF ‖F‖ (fun z=>F.norm_coe_le_norm _)
    change |∫f,F f*(d.pathGeneratorCompensated φ T hT.le t f-
      d.pathGeneratorCompensated φ T hT.le s f) ∂μ.map poly|≤_
    have hobs : StronglyMeasurable (fun f => F f*(d.pathGeneratorCompensated φ T hT.le t f-
        d.pathGeneratorCompensated φ T hT.le s f)) :=
      (F.continuous.mul ((hMC t).sub (hMC s))).stronglyMeasurable
    rw [integral_map_of_stronglyMeasurable hp hobs]
    exact integral_bounded_observation_error μ (fun z=>F (poly z)) (X s) (X t) (Y s) (Y t)
      (F.continuous.measurable.comp hp) (hXi s) (hXi t) (hYi s) (hYi t)
      ‖F‖ (R n+Q n) (norm_nonneg _) (fun z=>F.norm_coe_le_norm _) (he s) (he t) hz
  exact squeeze_zero_norm (fun n=>by simpa only [Real.norm_eq_abs] using hbound n)
    (by simpa using (hR0.add hQ0).const_mul (2*‖F‖))

end PlanarCoefficientField
end
end LSV
