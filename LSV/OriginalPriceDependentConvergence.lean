import LSV.OriginalVarianceGeometry

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A common continuous envelope gives strong local convergence. The
bound for the limit is deduced from convergence, not separately assumed. -/
theorem coefficient_local_L1_of_common_envelope (S : Set CoefficientSpace) (hS : MeasurableSet S)
    (fn : ℕ → CoefficientSpace → ℝ) (f g : CoefficientSpace → ℝ)
    (hm : ∀ n, Measurable (fn n)) (hfm : Measurable f) (hg : Continuous g)
    (hb : ∀ n z, |fn n z| ≤ g z)
    (ht : ∀ᵐ z ∂volume.restrict S, Tendsto (fun n => fn n z) atTop (𝓝 (f z)))
    (K : Set CoefficientSpace) (hK : IsCompact K) (hKS : K ⊆ S) :
    Tendsto (fun n => ∫ z in K, |fn n z-f z|) atTop (𝓝 0) := by
  have hts := (ae_restrict_iff' hS).mp ht
  have htK : ∀ᵐ z ∂volume.restrict K, Tendsto (fun n => fn n z) atTop (𝓝 (f z)) := by
    filter_upwards [hts.filter_mono ae_restrict_le,ae_restrict_mem hK.measurableSet] with z hz hzk
    exact hz (hKS hzk)
  have hmajor : Continuous (fun z => 2*g z) := continuous_const.mul hg
  have hh := tendsto_integral_of_dominated_convergence (μ:=volume.restrict K) (f:=fun _ => (0:ℝ))
    (F:=fun n z => |fn n z-f z|) (fun z => 2*g z)
    (fun n => ((hm n).aestronglyMeasurable.sub hfm.aestronglyMeasurable).norm)
    (hmajor.locallyIntegrable.integrableOn_isCompact hK)
    (fun n => by
      filter_upwards [htK] with z hz
      have hf : |f z| ≤ g z := le_of_tendsto hz.abs (Eventually.of_forall (fun k => hb k z))
      have hd := (abs_sub (fn n z) (f z)).trans (add_le_add (hb n z) hf)
      simpa only [Real.norm_eq_abs,abs_abs,two_mul] using hd)
    (by
      filter_upwards [htK] with z hz
      simpa only [sub_self,abs_zero] using (hz.sub_const (f z)).abs)
  simpa only [integral_zero] using hh

theorem originalLogVarianceApproximation_local_L1 (T : ℝ) (ell : CoefficientSpace → ℝ)
    (hm : Measurable ell)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ x y, |ell (t,(x,y))| ≤ C+e*y^2)
    (K : Set CoefficientSpace) (hK : IsCompact K)
    (hKT : K ⊆ {z : CoefficientSpace | z.1 ∈ Icc 0 T}) :
    Tendsto (fun n => ∫ z in K, |originalLogVarianceApproximation T n ell z-ell z|) atTop (𝓝 0) := by
  have hp := originalLogVarianceApproximation_properties T ell hm hg
  obtain ⟨C,-,hb⟩ := hp.2.2.2.1 1 (by norm_num)
  exact coefficient_local_L1_of_common_envelope _ (measurableSet_Icc.preimage measurable_fst)
    _ ell (fun z => C+1*z.2.2^2) (fun n => (hp.1 n).continuous.measurable) hm (by fun_prop)
    hb (hp.2.2.2.2.2.mono fun _ h => h.1) K hK hKT

/-- Both the variance and its inverse converge strongly locally, for the
same explicit sequence and without assuming any joint law. -/
theorem originalVarianceApproximation_local_L1 (T : ℝ) (ell : CoefficientSpace → ℝ)
    (hm : Measurable ell)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ x y, |ell (t,(x,y))| ≤ C+e*y^2)
    (K : Set CoefficientSpace) (hK : IsCompact K)
    (hKT : K ⊆ {z : CoefficientSpace | z.1 ∈ Icc 0 T}) :
    Tendsto (fun n => ∫ z in K, |originalVarianceApproximation T n ell z-Real.exp (ell z)|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z in K, |(originalVarianceApproximation T n ell z)⁻¹-(Real.exp (ell z))⁻¹|)
      atTop (𝓝 0) := by
  have hp := originalLogVarianceApproximation_properties T ell hm hg
  obtain ⟨hs,hgV⟩ := originalVarianceApproximation_two_sided_growth T ell hm hg
  obtain ⟨C,-,hb⟩ := hgV 1 (by norm_num)
  have ht := hp.2.2.2.2.2.mono (fun _ h => h.2)
  constructor
  · apply coefficient_local_L1_of_common_envelope _ (measurableSet_Icc.preimage measurable_fst)
      _ _ (fun z => C*Real.exp (1*z.2.2^2)) (fun n => (hs n).continuous.measurable)
      (Real.continuous_exp.measurable.comp hm) (by fun_prop) _ ht K hK hKT
    intro n z
    simpa only [abs_of_pos (Real.exp_pos _),originalVarianceApproximation] using (hb n z).1
  · apply coefficient_local_L1_of_common_envelope _ (measurableSet_Icc.preimage measurable_fst)
      _ _ (fun z => C*Real.exp (1*z.2.2^2)) (fun n => (hs n).continuous.measurable.inv)
      (Real.continuous_exp.measurable.comp hm).inv (by fun_prop) _ _ K hK hKT
    · intro n z
      change |(originalVarianceApproximation T n ell z)⁻¹| ≤ _
      rw [abs_of_pos (inv_pos.mpr (show 0 < originalVarianceApproximation T n ell z from Real.exp_pos _))]
      exact (hb n z).2
    · filter_upwards [ht] with z hz
      exact hz.inv₀ (Real.exp_ne_zero _)

/-- Local strong convergence of one permitted weak spatial derivative.
All approximating derivatives here are actual classical derivatives. -/
theorem originalSpaceTimeCoefficient_derivative_local_L1 (T : ℝ)
    (f D : CoefficientSpace → ℝ) (hm : Measurable f) (hDm : Measurable D)
    (hg : CoefficientSubGaussianGrowth (extendedSpaceTimeCoefficient T f))
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : CoefficientSpace | z.1 ∈ Icc 0 T}, |D z| ≤ C*Real.exp (e*z.2.2^2))
    (v : ℝ × ℝ)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakDirectionalDerivative (fun z => f (t,z)) (fun z => D (t,z)) v)
    (K : Set CoefficientSpace) (hK : IsCompact K)
    (hKT : K ⊆ {z : CoefficientSpace | z.1 ∈ Icc 0 T}) :
    Tendsto (fun n => ∫ z in K,
      |fderiv ℝ (periodicSpaceTimeCoefficient n (extendedSpaceTimeCoefficient T f)) z (0,v)-D z|)
      atTop (𝓝 0) := by
  obtain ⟨hb,ht⟩ := originalSpaceTimeCoefficient_derivative_properties T f D hm hDm hg hgD v hsec
  obtain ⟨C,-,hb⟩ := hb 1 (by norm_num)
  have hi := coefficientGrowth_locallyIntegrable _ (extendedSpaceTimeCoefficient_measurable T f hm) hg
  have hs (n : ℕ) : ContDiff ℝ ∞ (periodicSpaceTimeCoefficient n (extendedSpaceTimeCoefficient T f)) :=
    periodicSpaceTimeCoefficient_smooth n _ hi
  apply coefficient_local_L1_of_common_envelope _ (measurableSet_Icc.preimage measurable_fst)
    _ D (fun z => C*Real.exp (1*z.2.2^2)) _ hDm (by fun_prop) hb ht K hK hKT
  intro n
  have hd : ContDiff ℝ ∞ (fun z => fderiv ℝ
      (periodicSpaceTimeCoefficient n (extendedSpaceTimeCoefficient T f)) z (0,v)) :=
    ((hs n).fderiv_right (by simp)).clm_apply contDiff_const
  exact hd.continuous.measurable

theorem originalLogVarianceApproximation_derivative_local_L1 (T : ℝ)
    (ell D : CoefficientSpace → ℝ) (hm : Measurable ell) (hDm : Measurable D)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ x y, |ell (t,(x,y))| ≤ C+e*y^2)
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : CoefficientSpace | z.1 ∈ Icc 0 T}, |D z| ≤ C*Real.exp (e*z.2.2^2))
    (v : ℝ × ℝ)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakDirectionalDerivative (fun z => ell (t,z)) (fun z => D (t,z)) v)
    (K : Set CoefficientSpace) (hK : IsCompact K)
    (hKT : K ⊆ {z : CoefficientSpace | z.1 ∈ Icc 0 T}) :
    Tendsto (fun n => ∫ z in K,
      |fderiv ℝ (originalLogVarianceApproximation T n ell) z (0,v)-D z|) atTop (𝓝 0) :=
  originalSpaceTimeCoefficient_derivative_local_L1 T ell D hm hDm
    (coefficient_subquadratic_implies_growth _ (extendedSpaceTimeCoefficient_subquadratic T ell hg))
    hgD v hsec K hK hKT

/-- Local L1 convergence of rho and rho_y; no rho_x is assumed. -/
theorem originalCorrelationApproximation_local_L1 (T B : ℝ) (hB : 0 ≤ B)
    (rho D : CoefficientSpace → ℝ) (hm : Measurable rho) (hDm : Measurable D)
    (hb : ∀ t ∈ Icc 0 T, ∀ x y, |rho (t,(x,y))| ≤ B)
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : CoefficientSpace | z.1 ∈ Icc 0 T}, |D z| ≤ C*Real.exp (e*z.2.2^2))
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakDirectionalDerivative (fun z => rho (t,z)) (fun z => D (t,z)) (0,1))
    (K : Set CoefficientSpace) (hK : IsCompact K)
    (hKT : K ⊆ {z : CoefficientSpace | z.1 ∈ Icc 0 T}) :
    Tendsto (fun n => ∫ z in K, |originalCorrelationApproximation T n rho z-rho z|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z in K,
      |fderiv ℝ (originalCorrelationApproximation T n rho) z coefficientFactorDirection-D z|)
      atTop (𝓝 0) := by
  have hp := originalCorrelationApproximation_properties T B hB rho D hm hDm hb hgD hsec
  obtain ⟨C,-,hdb⟩ := hp.2.2.2.2.1 1 (by norm_num)
  constructor
  · exact coefficient_local_L1_of_common_envelope _ (measurableSet_Icc.preimage measurable_fst)
      _ rho (fun _ => B) (fun n => (hp.1 n).continuous.measurable) hm continuous_const hp.2.2.2.1
      (hp.2.2.2.2.2.mono fun _ h => h.1) K hK hKT
  · apply coefficient_local_L1_of_common_envelope _ (measurableSet_Icc.preimage measurable_fst)
      _ D (fun z => C*Real.exp (1*z.2.2^2)) _ hDm (by fun_prop) hdb
      (hp.2.2.2.2.2.mono fun _ h => h.2) K hK hKT
    intro n
    have hd : ContDiff ℝ ∞ (fun z => fderiv ℝ (originalCorrelationApproximation T n rho) z
        coefficientFactorDirection) := ((hp.1 n).fderiv_right (by simp)).clm_apply contDiff_const
    exact hd.continuous.measurable

end
end LSV
