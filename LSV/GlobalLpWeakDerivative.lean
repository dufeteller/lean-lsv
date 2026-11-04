import LSV.LpFunctionalGlobalRepresentation
import LSV.LpWeakDerivativeStrongLimit

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- Global distributional Lr representation with the exact exponent and
budget. Finite-measure regions are used only to construct and glue the
Radon--Nikodym densities. The test space need not be dense in Lq. -/
theorem global_lp_weak_derivative_of_test_bound
    (A : ℕ→Set Ω) (hA : ∀ n,MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : ⋃ n,A n=univ) (hfin : ∀ n,μ (A n)<∞)
    (r s : ℝ) (hrs : r.HolderConjugate s) [Fact (1≤ENNReal.ofReal s)]
    (p : Ω→ℝ) (test div : T→ₗ[ℝ](Ω→ℝ))
    (htm : ∀ t,Measurable (test t))
    (htb : ∀ t,∃ C : ℝ,0≤C ∧ ∀ z,|test t z|≤C)
    (hts : ∀ t,∃ n,Function.support (test t)⊆A n)
    (hm : ∀ t,MemLp (test t) (ENNReal.ofReal s) μ)
    (hi : ∀ t,Integrable (fun z=>p z*div t z) μ)
    (B : ℝ) (hB : 0≤B)
    (hb : ∀ t,|∫ z,p z*div t z ∂μ|≤B*‖(hm t).toLp (test t)‖) :
    ∃ D : Ω→ℝ,Measurable D ∧ MemLp D (ENNReal.ofReal r) μ ∧
      Integrable (fun z=>|D z|^r) μ ∧ (∫ z,|D z|^r ∂μ)≤B^r ∧
      ∀ t,(∫ z,D z*test t z ∂μ)=-(∫ z,p z*div t z ∂μ) := by
  let j:=lpTestMap (μ:=μ) (ENNReal.ofReal s) test hm
  let l:=weakTestFunctional (μ:=μ) p div hi
  have hl (t : T) : ‖l t‖≤B*‖j t‖ := by
    change ‖-(∫ z,p z*div t z ∂μ)‖≤B*‖(hm t).toLp (test t)‖
    simpa only [norm_neg,Real.norm_eq_abs] using hb t
  let lr : j.range→L[ℝ]ℝ:=l.compLeftInverse j
  have he (t : T) : lr ⟨j t,LinearMap.mem_range_self j t⟩=l t :=
    l.compLeftInverse_apply_of_bdd j ⟨B,hl⟩ t (j t) rfl
  have hn : ‖lr‖≤B := by
    apply lr.opNorm_le_bound hB
    intro u
    obtain ⟨t,ht⟩:=u.property
    have hu:u=⟨j t,LinearMap.mem_range_self j t⟩:=Subtype.ext ht.symm
    rw [hu,he]
    exact hl t
  obtain ⟨Λ,hΛ,hnΛ⟩:=exists_extension_norm_eq j.range lr
  obtain ⟨D,hDm,hDr,hDi,hDb,hrep⟩:=lpFunctional_exists_power_density_on_cover
    μ A hA hmono hcover hfin r s hrs Λ
  refine ⟨D,hDm,hDr,hDi,hDb.trans ?_,?_⟩
  · exact Real.rpow_le_rpow (norm_nonneg Λ) (hnΛ.trans_le hn) hrs.nonneg
  · intro t
    rw [←hrep (test t) (htm t) (htb t) (hts t) (hm t)]
    change Λ (j t)=l t
    exact (hΛ ⟨j t,LinearMap.mem_range_self j t⟩).trans (he t)

/-- Passing genuine derivative identities and a uniform Lr budget to the
same limit function. Only convergence of the linear test pairings is needed;
no weak limit of the gradients, no candidate gradient and no higher moment
is supplied. The next root application derives these pairings from strong
L1 convergence of the densities. -/
theorem global_lp_weak_derivative_of_test_limit
    (A : ℕ→Set Ω) (hA : ∀ n,MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : ⋃ n,A n=univ) (hfin : ∀ n,μ (A n)<∞)
    (r s : ℝ) (hrs : r.HolderConjugate s)
    (u : ℕ→Ω→ℝ) (p : Ω→ℝ) (g : ℕ→Ω→ℝ)
    (test div : T→ₗ[ℝ](Ω→ℝ))
    (htm : ∀ t,Measurable (test t))
    (htb : ∀ t,∃ C : ℝ,0≤C ∧ ∀ z,|test t z|≤C)
    (hts : ∀ t,∃ n,Function.support (test t)⊆A n)
    (hm : ∀ t,MemLp (test t) (ENNReal.ofReal s) μ)
    (hi : ∀ t,Integrable (fun z=>p z*div t z) μ)
    (hlim : ∀ t,Tendsto (fun n=>∫ z,u n z*div t z ∂μ) atTop (𝓝 (∫ z,p z*div t z ∂μ)))
    (hg : ∀ n,MemLp (g n) (ENNReal.ofReal r) μ)
    (E : ℝ) (hE : 0≤E) (hgi : ∀ n,(∫ z,|g n z|^r ∂μ)≤E)
    (hibp : ∀ t,∀ᶠ n in atTop,(∫ z,g n z*test t z ∂μ)=-(∫ z,u n z*div t z ∂μ)) :
    ∃ D : Ω→ℝ,Measurable D ∧ MemLp D (ENNReal.ofReal r) μ ∧
      Integrable (fun z=>|D z|^r) μ ∧ (∫ z,|D z|^r ∂μ)≤E ∧
      ∀ t,(∫ z,D z*test t z ∂μ)=-(∫ z,p z*div t z ∂μ) := by
  letI : Fact (1≤ENNReal.ofReal s):=⟨by
    simpa only [←ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hrs.symm.lt.le⟩
  have hn (t : T) : ‖(hm t).toLp (test t)‖=(∫ z,|test t z|^s ∂μ)^(1/s) := by
    rw [Lp.norm_toLp,MemLp.eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_pos.mpr hrs.symm.pos).ne' ENNReal.ofReal_ne_top (hm t),
      ENNReal.toReal_ofReal hrs.symm.nonneg]
    simp only [Real.norm_eq_abs]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg (fun z=>Real.rpow_nonneg (abs_nonneg _) _)) _)]
    simp only [one_div]
  have happrox (n : ℕ) (t : T) : |∫ z,g n z*test t z ∂μ|≤E^(1/r)*‖(hm t).toLp (test t)‖ := by
    calc
      |∫ z,g n z*test t z ∂μ|≤∫ z,‖g n z‖*‖test t z‖ ∂μ := by
        simpa only [Real.norm_eq_abs,abs_mul] using norm_integral_le_integral_norm (fun z=>g n z*test t z)
      _ ≤ (∫ z,‖g n z‖^r ∂μ)^(1/r)*(∫ z,‖test t z‖^s ∂μ)^(1/s) :=
        integral_mul_norm_le_Lp_mul_Lq hrs (hg n) (hm t)
      _ ≤ E^(1/r)*‖(hm t).toLp (test t)‖ := by
        simp only [Real.norm_eq_abs]
        rw [hn t]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (integral_nonneg (fun z=>Real.rpow_nonneg (abs_nonneg _) _))
            (hgi n) (one_div_nonneg.mpr hrs.nonneg))
          (Real.rpow_nonneg (integral_nonneg (fun z=>Real.rpow_nonneg (abs_nonneg _) _)) _)
  have hb (t : T) : |∫ z,p z*div t z ∂μ|≤E^(1/r)*‖(hm t).toLp (test t)‖ := by
    apply le_of_tendsto (hlim t).abs
    filter_upwards [hibp t] with n he
    have hh:=happrox n t
    rw [he,abs_neg] at hh
    exact hh
  obtain ⟨D,hDm,hDr,hDi,hDb,hweak⟩:=global_lp_weak_derivative_of_test_bound A hA hmono hcover hfin
    r s hrs p test div htm htb hts hm hi (E^(1/r)) (Real.rpow_nonneg hE _) hb
  refine ⟨D,hDm,hDr,hDi,?_,hweak⟩
  have he:(E^(1/r))^r=E := by
    rw [←Real.rpow_mul hE,one_div_mul_cancel hrs.ne_zero,Real.rpow_one]
  simpa only [he] using hDb

end
end LSV
