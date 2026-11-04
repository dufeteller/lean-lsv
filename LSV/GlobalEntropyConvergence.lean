import LSV.SpatialEntropyTails
import LSV.GlobalL1Exhaustion
import LSV.MarginalConvergence

open MeasureTheory Set Filter
open scoped Topology
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Global entropy convergence on an infinite domain from the actual book
estimates: any m>1 density moment (in particular 7/4), the W² position moment,
and local finite-measure sublevels. No uniform global L² estimate or lower
bound on a scalar marginal is used. Spatial tails are PROVED internally. -/
theorem global_entropy_L1 (pn : ℕ → Ω → ℝ) (p W : Ω → ℝ) (m Cm Cw : ℝ)
    (hmpos : 1 < m) (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (hW : Measurable W) (hWone : ∀ x, 1 ≤ W x)
    (hfinite : ∀ N : ℕ, IsFiniteMeasure (μ.restrict {x | W x ≤ (N:ℝ)+1}))
    (href : Integrable (fun x => Real.exp (-W x-1)) μ)
    (hpp : ∀ n, ∀ᵐ x ∂μ, 0 ≤ pn n x)
    (hpae : ∀ᵐ x ∂μ, Tendsto (fun n => pn n x) atTop (𝓝 (p x)))
    (hpm : ∀ n, Integrable (fun x => (pn n x)^m) μ)
    (hpmb : ∀ n, (∫ x, (pn n x)^m ∂μ) ≤ Cm)
    (hWm : ∀ n, Integrable (fun x => (W x)^2*pn n x) μ)
    (hWmb : ∀ n, (∫ x, (W x)^2*pn n x ∂μ) ≤ Cw) :
    Integrable (fun x => p x*Real.log (p x)) μ ∧
    Tendsto (fun n => ∫ x, |pn n x*Real.log (pn n x)-p x*Real.log (p x)| ∂μ)
      atTop (𝓝 0) := by
  have hpp' : ∀ᵐ x ∂μ, 0 ≤ p x := by
    filter_upwards [ae_all_iff.mpr hpp,hpae] with x hx ht
    exact ge_of_tendsto ht (Eventually.of_forall hx)
  have hmt : ∀ᵐ x ∂μ, Tendsto (fun n => (pn n x)^m) atTop (𝓝 ((p x)^m)) :=
    hpae.mono (fun x hx => hx.rpow_const (Or.inr (by linarith : 0 ≤ m)))
  have hmlim := nonnegative_fatou_bound (fun n x => (pn n x)^m) (fun x => (p x)^m) Cm
    hpm ((Real.continuous_rpow_const (by linarith : 0 ≤ m)).comp_aestronglyMeasurable hp.aestronglyMeasurable)
    (fun n => (hpp n).mono (fun x hx => Real.rpow_nonneg hx _))
    (hpp'.mono (fun x hx => Real.rpow_nonneg hx _)) hpmb hmt
  have hwlim := nonnegative_fatou_bound (fun n x => (W x)^2*pn n x)
    (fun x => (W x)^2*p x) Cw hWm ((hW.aestronglyMeasurable.pow 2).mul hp.aestronglyMeasurable)
    (fun n => (hpp n).mono (fun x hx => mul_nonneg (sq_nonneg _) hx))
    (hpp'.mono (fun x hx => mul_nonneg (sq_nonneg _) hx)) hWmb
    (hpae.mono (fun x hx => hx.const_mul ((W x)^2)))
  have hWone' : ∀ᵐ x ∂μ, 1 ≤ W x := Eventually.of_forall hWone
  have hen (n : ℕ) : Integrable (fun x => pn n x*Real.log (pn n x)) μ :=
    (entropy_parts_integrable (pn n) W m hmpos (hpn n) hW.aestronglyMeasurable
      (hpp n) hWone' (hpm n) (hWm n) href).2.2
  have he : Integrable (fun x => p x*Real.log (p x)) μ :=
    (entropy_parts_integrable p W m hmpos hp hW.aestronglyMeasurable
      hpp' hWone' hmlim.1 hwlim.1 href).2.2
  refine ⟨he,?_⟩
  let A := fun N : ℕ => {x | W x ≤ (N:ℝ)+1}
  have hA (N : ℕ) : MeasurableSet (A N) := measurableSet_le hW measurable_const
  apply global_L1_of_local_tight (fun n x => pn n x*Real.log (pn n x))
    (fun x => p x*Real.log (p x)) A hen he hA
    (hpae.mono (fun x hx => Real.continuous_mul_log.continuousAt.tendsto.comp hx))
  · intro ε hε
    have hCm : 0 ≤ Cm := (integral_nonneg_of_ae ((hpp 0).mono
      (fun x hx => Real.rpow_nonneg hx m))).trans (hpmb 0)
    let η := ε/(4*(Cm+1))
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨K,hK,hgrowth⟩ := positive_entropy_growth m η hmpos hη
    have hcost : η*Cm ≤ ε/4 := by
      dsimp [η]
      calc
        _ = (ε*Cm)/(4*(Cm+1)) := by ring
        _ ≤ ε/4 := (div_le_iff₀ (by positivity : 0 < 4*(Cm+1))).mpr (by nlinarith)
    have hRtop : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hrate : Tendsto (fun N : ℕ => (K+1)*Cw/((N:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using hRtop.inv_tendsto_atTop.const_mul ((K+1)*Cw)
    have hrefTail := integrable_sublevel_tail_tendsto (fun x => Real.exp (-W x-1)) W href hW
    have hsum := hrate.add hrefTail
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hsum (ε/2) (by linarith)
    have hsmall : (K+1)*Cw/((N:ℝ)+1)+(∫ x in {x | (N:ℝ)+1 < W x}, Real.exp (-W x-1) ∂μ) < ε/2 := by
      have hh := hN N le_rfl
      simp only [add_zero,Real.dist_eq,sub_zero] at hh
      exact (le_abs_self _).trans_lt hh
    refine ⟨N,?_⟩
    intro n
    have hb := absolute_entropy_tail (pn n) W ((N:ℝ)+1) m η K Cm Cw hmpos (by have hh : (0:ℝ) ≤ N := Nat.cast_nonneg N; linarith)
      (le_of_lt hη) hK (hpn n) hW.aestronglyMeasurable (hpp n) hWone'
      (hpm n) (hpmb n) (hWm n) (hWmb n) href hgrowth
    have heq : (A N)ᶜ = {x | (N:ℝ)+1 < W x} := by ext x; simp only [A,mem_compl_iff,mem_setOf_eq,not_le]
    rw [heq]
    linarith
  · intro N
    letI : IsFiniteMeasure (μ.restrict (A N)) := hfinite N
    have hmb (n : ℕ) : (∫ x in A N, (pn n x)^m ∂μ) ≤ Cm :=
      (setIntegral_le_integral (hpm n) ((hpp n).mono (fun x hx => Real.rpow_nonneg hx m))).trans (hpmb n)
    have hCm : 0 ≤ Cm := (integral_nonneg_of_ae ((hpp 0).mono
      (fun x hx => Real.rpow_nonneg hx m))).trans (hpmb 0)
    exact (entropy_vitali_Lp (μ := μ.restrict (A N)) pn p m Cm hmpos
      (fun n => (hpn n).aestronglyMeasurable.restrict) (fun n => (hpm n).restrict) hCm hmb
      (fun n => (hpp n).filter_mono ae_restrict_le) (hpae.filter_mono ae_restrict_le)).2


/-- Instantiation on (δ,T)×R² (or any finite time measure), with exactly the
mass, fourth moments and m-moment available for the zero-extended tori. -/
theorem book_cylinder_entropy_L1 {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) [IsFiniteMeasure κ]
    (pn : ℕ → Z × (ℝ × ℝ) → ℝ) (p : Z × (ℝ × ℝ) → ℝ)
    (m Cm Cmass Cx Cy : ℝ) (hmpos : 1 < m)
    (hpn : ∀ n, Integrable (pn n) (κ.prod volume)) (hp : Integrable p (κ.prod volume))
    (hpp : ∀ n, ∀ᵐ z ∂κ.prod volume, 0 ≤ pn n z)
    (hpae : ∀ᵐ z ∂κ.prod volume, Tendsto (fun n => pn n z) atTop (𝓝 (p z)))
    (hpm : ∀ n, Integrable (fun z => (pn n z)^m) (κ.prod volume))
    (hpmb : ∀ n, (∫ z, (pn n z)^m ∂κ.prod volume) ≤ Cm)
    (hmass : ∀ n, (∫ z, pn n z ∂κ.prod volume) ≤ Cmass)
    (hx : ∀ n, Integrable (fun z => z.2.1^4*pn n z) (κ.prod volume))
    (hy : ∀ n, Integrable (fun z => z.2.2^4*pn n z) (κ.prod volume))
    (hxb : ∀ n, (∫ z, z.2.1^4*pn n z ∂κ.prod volume) ≤ Cx)
    (hyb : ∀ n, (∫ z, z.2.2^4*pn n z ∂κ.prod volume) ≤ Cy) :
    Integrable (fun z => p z*Real.log (p z)) (κ.prod volume) ∧
    Tendsto (fun n => ∫ z, |pn n z*Real.log (pn n z)-p z*Real.log (p z)| ∂κ.prod volume)
      atTop (𝓝 0) := by
  have hw (n : ℕ) := position_moment_from_fourth κ (pn n) (hpn n) (hpp n) (hx n) (hy n)
  apply global_entropy_L1 (μ := κ.prod volume) pn p (fun z => spatialWeight z.2) m Cm
    (3*(Cmass+Cx+Cy)) hmpos hpn hp (spatialWeight_measurable.comp measurable_snd)
    (fun z => spatialWeight_one_le z.2) (time_spatial_sublevel_finite κ)
    (integrable_time_spatial_reference κ) hpp hpae hpm hpmb (fun n => (hw n).1)
  intro n
  have hh := (hw n).2
  linarith [hmass n,hxb n,hyb n]

/-- Scalar marginal version, using its own fourth-order position bound.
No positive lower bound on q over R is required. -/
theorem book_price_entropy_L1 {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) [IsFiniteMeasure κ]
    (qn : ℕ → Z × ℝ → ℝ) (q : Z × ℝ → ℝ) (m Cm Cw : ℝ) (hmpos : 1 < m)
    (hqn : ∀ n, Integrable (qn n) (κ.prod volume)) (hq : Integrable q (κ.prod volume))
    (hqpos : ∀ n, ∀ᵐ z ∂κ.prod volume, 0 ≤ qn n z)
    (hqt : ∀ᵐ z ∂κ.prod volume, Tendsto (fun n => qn n z) atTop (𝓝 (q z)))
    (hqm : ∀ n, Integrable (fun z => (qn n z)^m) (κ.prod volume))
    (hqmb : ∀ n, (∫ z, (qn n z)^m ∂κ.prod volume) ≤ Cm)
    (hWm : ∀ n, Integrable (fun z => (priceWeight z.2)^2*qn n z) (κ.prod volume))
    (hWmb : ∀ n, (∫ z, (priceWeight z.2)^2*qn n z ∂κ.prod volume) ≤ Cw) :
    Integrable (fun z => q z*Real.log (q z)) (κ.prod volume) ∧
    Tendsto (fun n => ∫ z, |qn n z*Real.log (qn n z)-q z*Real.log (q z)| ∂κ.prod volume)
      atTop (𝓝 0) :=
  global_entropy_L1 qn q (fun z => priceWeight z.2) m Cm Cw hmpos hqn hq
    (priceWeight_measurable.comp measurable_snd) (fun z => priceWeight_one_le z.2)
    (time_price_sublevel_finite κ) (integrable_price_reference.comp_snd κ)
    hqpos hqt hqm hqmb hWm hWmb


/-- The scalar marginal's uniform upper bound and mass already imply its
m-moment. This does NOT impose a positive global lower bound on q. -/
theorem bounded_density_power_moment (q : Ω → ℝ) (m B : ℝ) (hmpos : 1 < m)
    (hq : Integrable q μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hb : ∀ᵐ x ∂μ, q x ≤ B) :
    Integrable (fun x => (q x)^m) μ ∧
    (∫ x, (q x)^m ∂μ) ≤ B^(m-1)*(∫ x, q x ∂μ) := by
  have hpoint : ∀ᵐ x ∂μ, (q x)^m ≤ B^(m-1)*q x := by
    filter_upwards [hpos,hb] with x hx hy
    have hh := Real.rpow_le_rpow hx hy (by linarith : 0 ≤ m-1)
    have he : (q x)^m = (q x)^(m-1)*q x := by
      have hi := Real.rpow_add_one' hx (by linarith : m-1+1 ≠ 0)
      convert hi using 1 <;> congr 1 <;> ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hh hx
  have hi : Integrable (fun x => (q x)^m) μ := by
    apply (hq.const_mul (B^(m-1))).mono'
      ((Real.continuous_rpow_const (by linarith : 0 ≤ m)).comp_aestronglyMeasurable hq.aestronglyMeasurable)
    filter_upwards [hpos,hpoint] with x hx hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx m)] using hy
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi (hq.const_mul (B^(m-1))) hpoint
  rw [integral_const_mul] at hh
  exact hh

end
end LSV
