import LSV.Classical.WholeSpaceGaussianApproximationFamily

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- The terminal exit probability bounds the error of every bounded
marginal test at every earlier time. -/
theorem planarPathMarginal_test_bound_of_comparison (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ)
    (q : ProbabilityMeasure (ℝ×ℝ)) (t : Icc (0:ℝ) T)
    (hd : planarKilledLaw T P R t ≤ (q:Measure (ℝ×ℝ)))
    (f : ℝ×ℝ→ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hb : ∀z,|f z|≤B) :
    |(∫z,f z ∂(planarPathMarginal T hT P t.1:Measure (ℝ×ℝ)))-
      (∫z,f z ∂(q:Measure (ℝ×ℝ)))| ≤
      2*B*(P:Measure _).real {w | ¬PlanarPathAlive R ⟨T,hT,le_rfl⟩ w} := by
  let tT : Icc (0:ℝ) T := ⟨T,hT,le_rfl⟩
  have ha := planarKilledLaw_marginal_test_bound T hT P R t f hf B hB hb
  have hq := dominated_subprobability_test_bound q (planarKilledLaw T P R t) hd f hf B hB hb
  let A := ∫z,f z ∂(planarPathMarginal T hT P t.1:Measure (ℝ×ℝ))
  let K := ∫z,f z ∂planarKilledLaw T P R t
  let Q := ∫z,f z ∂(q:Measure (ℝ×ℝ))
  have hx : (P:Measure _).real {w | ¬PlanarPathAlive R t w} ≤
      (P:Measure _).real {w | ¬PlanarPathAlive R tT w} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw hwt
    exact hw (planarPathAlive_of_le R t tT t.2.2 w hwt)
  rw [planarPath_exit_probability_eq_deficit] at hx
  change |A-Q|≤_
  calc
    _ = |(A-K)+(K-Q)| := by congr 1; ring
    _ ≤ |A-K|+|K-Q| := abs_add_le _ _
    _ ≤ B*(1-(planarKilledLaw T P R t).real univ)+B*(1-(planarKilledLaw T P R t).real univ) :=
      add_le_add ha hq
    _ ≤ _ := by
      change _ ≤ 2*B*(P:Measure _).real {w | ¬PlanarPathAlive R tT w}
      linarith [mul_le_mul_of_nonneg_left hx hB]

/-- Every converging subsequence on continuous paths retains the
already identified one-time marginals. -/
theorem planarPath_limit_marginals_of_diagonal (T : ℝ) (hT : 0≤T)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ))
    (hm : ∀t : Icc (0:ℝ) T,Tendsto (fun m=>planarPathMarginal T hT (P m) t.1)
      atTop (𝓝 (q t.1)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (Pideal : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hPideal : Tendsto (P ∘ σ) atTop (𝓝 Pideal)) :
    ∀t : Icc (0:ℝ) T, planarPathMarginal T hT Pideal t.1=q t.1 := by
  intro t
  have hc := ProbabilityMeasure.continuous_map
    (show Continuous (fun f : C(Icc (0:ℝ) T,ℝ×ℝ) => f t) by fun_prop)
  have hh := hc.continuousAt.tendsto.comp hPideal
  have hq := (hm t).comp hσ.tendsto_atTop
  simp only [Function.comp_def,planarPathMarginal_of_mem T hT _ t] at hq ⊢
  exact tendsto_nhds_unique hh hq

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Select one concrete localized SDE law for each smoothing parameter,
with controlled exit and narrow convergence to the original marginals. -/
theorem localizedGaussianEuler_diagonal_marginals_with_test_martingales
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℕ→ℝ) (hε : ∀m,0<ε m) (he : Tendsto ε atTop (𝓝 0)) :
    ∃n : ℕ→ℕ, ∃P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      (∀m,m≤n m) ∧
      (∀m,(P m).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ (ε m)) ∧
      (∀m,d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H (ε m) (4*n m+3)) (P m)) ∧
      (∀m,∀t : Icc (0:ℝ) d.T,planarKilledLaw d.T (P m) (2*((n m:ℝ)+1)) t≤
        (C.timeGaussianLaw (ε m) t.1:Measure (ℝ×ℝ))) ∧
      (∀m,(P m:Measure _).real
        {f | ¬PlanarPathAlive (2*((n m:ℝ)+1)) ⟨d.T,hT.le,le_rfl⟩ f}≤ε m) ∧
      (∀t : Icc (0:ℝ) d.T,Tendsto (fun m=>planarPathMarginal d.T hT.le (P m) t.1)
        atTop (𝓝 (C.law t.1))) ∧
      (∀m,∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        Martingale ((C.localizedGaussianField H (ε m) (4*n m+3)).pathGeneratorCompensated φ d.T hT.le)
          (planarNaturalPathFiltration d.T) (P m:Measure _)) := by
  classical
  choose laws hinit hsde hdom hexit _ hM using
    fun m => C.localizedGaussianEuler_family_with_test_martingales H hlampos hi₀ (ε m) (hε m)
  have hnex (m : ℕ) : ∃n : ℕ, m≤n ∧ (laws m n:Measure _).real
      {f | ¬PlanarPathAlive (2*((n:ℝ)+1)) ⟨d.T,hT.le,le_rfl⟩ f}≤ε m := by
    have ha := (hexit m).eventually (gt_mem_nhds (hε m))
    obtain ⟨n,hn,hm⟩ := (eventually_atTop.2 ⟨m,fun _ h => h⟩ |>.and ha).exists
    exact ⟨n,hn,hm.le⟩
  choose n hn hnexit using hnex
  let P := fun m => laws m (n m)
  refine ⟨n,P,hn,fun m=>hinit m (n m),fun m=>hsde m (n m),
    fun m=>hdom m (n m),hnexit,?_,fun m=>hM m (n m)⟩
  intro t
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let U := fun m => ∫z,f z ∂(planarPathMarginal d.T hT.le (P m) t.1:Measure (ℝ×ℝ))
  let V := fun m => ∫z,f z ∂(C.timeGaussianLaw (ε m) t.1:Measure (ℝ×ℝ))
  have htarg : Tendsto V atTop (𝓝 (∫z,f z ∂(C.law t.1:Measure (ℝ×ℝ)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      ((C.timeGaussianLaw_tendsto t.1).comp he) f
  have hdiff : Tendsto (fun m=>U m-V m) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _=>norm_nonneg _) (fun m=>?_)
      (by simpa only [mul_zero] using he.const_mul (2*‖f‖))
    rw [Real.norm_eq_abs]
    exact (planarPathMarginal_test_bound_of_comparison d.T hT.le (P m) _
      (C.timeGaussianLaw (ε m) t.1) t (hdom m (n m) t) f f.continuous.measurable
      ‖f‖ (norm_nonneg _) (fun z => f.norm_coe_le_norm z)).trans
        (mul_le_mul_of_nonneg_left (hnexit m) (by positivity))
  change Tendsto U _ _
  simpa only [sub_add_cancel,zero_add] using hdiff.add htarg

/-- Original marginal-only interface, obtained from the same richer
diagonal selection without imposing any martingale assumption. -/
theorem localizedGaussianEuler_diagonal_marginals
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε:ℕ→ℝ) (hε:∀m,0<ε m) (he:Tendsto ε atTop (𝓝 0)) :
    ∃n:ℕ→ℕ,∃P:ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      (∀m,m≤n m) ∧
      (∀m,(P m).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ (ε m)) ∧
      (∀m,d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H (ε m) (4*n m+3)) (P m)) ∧
      (∀m,∀t:Icc (0:ℝ) d.T,planarKilledLaw d.T (P m) (2*((n m:ℝ)+1)) t≤
        (C.timeGaussianLaw (ε m) t.1:Measure (ℝ×ℝ))) ∧
      (∀m,(P m:Measure _).real {f | ¬PlanarPathAlive (2*((n m:ℝ)+1)) ⟨d.T,hT.le,le_rfl⟩ f}≤ε m) ∧
      ∀t:Icc (0:ℝ) d.T,Tendsto (fun m=>planarPathMarginal d.T hT.le (P m) t.1)
        atTop (𝓝 (C.law t.1)) := by
  obtain ⟨n,P,hn,hi,hs,hd,hb,hm,_⟩ :=
    C.localizedGaussianEuler_diagonal_marginals_with_test_martingales H hlampos hi₀ ε hε he
  exact ⟨n,P,hn,hi,hs,hd,hb,hm⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
