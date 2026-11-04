import LSV.GaussianVolterraSeriesIdentification

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Spatial almost-everywhere identities are enough inside a Volterra
convolution; the exceptional spatial set may depend on the time slice. -/
theorem signedVolterraAction_congr_positive_ae
    (f g : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (t y : ℝ) (ht : 0<t)
    (he : ∀ u∈Ioo 0 t,∀ᵐ z,f (u,z)=g (u,z)) :
    signedVolterraAction f H (t,y)=signedVolterraAction g H (t,y) := by
  apply intervalIntegral.integral_congr_uIoo
  intro u hu
  rw [uIoo_of_le ht.le] at hu
  apply integral_congr_ae
  filter_upwards [he u hu] with z hz
  rw [hz]

theorem signedVolterraIterate_telescope_ae
    (q g : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (hq : Measurable q) (hH : Measurable H)
    (T c D C : ℝ) (hc : 0<c) (hD : 0≤D) (hC : 0≤C)
    (hqb : ∀ u∈Ioc 0 T,∀ z,|q (u,z)|≤D*gaussianTimeKernel (1/2) u)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (heq : ∀ t∈Ioc 0 T,∀ᵐ y,q (t,y)=g (t,y)+signedVolterraAction q H (t,y))
    (n : ℕ) : ∀ t∈Ioc 0 T,∀ᵐ y,
      signedVolterraIterate g H n (t,y)=signedVolterraIterate q H n (t,y)-
        signedVolterraIterate q H (n+1) (t,y) := by
  induction n with
  | zero =>
    intro t ht
    filter_upwards [heq t ht] with y hy
    change g (t,y)=q (t,y)-signedVolterraAction q H (t,y)
    linarith
  | succ n hn =>
    intro t ht
    apply ae_of_all
    intro y
    have h₁ := signedVolterraIterate_product_integrable q H hq hH T c D C hc hD hC hqb hHb n t y ht.1 ht.2
    have h₂ := signedVolterraIterate_product_integrable q H hq hH T c D C hc hD hC hqb hHb (n+1) t y ht.1 ht.2
    change signedVolterraAction (signedVolterraIterate g H n) H (t,y)=_
    calc
      _ = signedVolterraAction (fun z=>signedVolterraIterate q H n z-
          signedVolterraIterate q H (n+1) z) H (t,y) := by
        apply signedVolterraAction_congr_positive_ae _ _ H t y ht.1
        intro u hu
        exact hn u ⟨hu.1,hu.2.le.trans ht.2⟩
      _ = signedVolterraAction (signedVolterraIterate q H n) H (t,y)-
          signedVolterraAction (signedVolterraIterate q H (n+1)) H (t,y) :=
        signedVolterraAction_sub _ _ H t y ht.1 h₁ h₂
      _ = _ := rfl

/-- An absolutely summable remainder sequence telescopes to its initial
value, with no convergence premise about the difference sequence. -/
theorem summable_remainder_differences (r p : ℕ → ℝ) (hr : Summable r)
    (he : ∀ n,p n=r n-r (n+1)) : HasSum p (r 0) ∧ Summable (fun n=>|p n|) := by
  have hp : Summable p := (hr.sub ((summable_nat_add_iff 1).mpr hr)).congr (fun n=>(he n).symm)
  have hfinite (n : ℕ) : (∑ i∈Finset.range n,p i)=r 0-r n := by
    induction n with
    | zero => simp
    | succ n hn => rw [Finset.sum_range_succ,hn,he n]; ring
  have hlim := (tendsto_const_nhds (x:=r 0) (f:=atTop (α:=ℕ))).sub hr.tendsto_atTop_zero
  have hfiniteLim : Tendsto (fun n=>∑ i∈Finset.range n,p i) atTop (𝓝 (r 0)) := by
    simpa only [hfinite,sub_zero] using hlim
  exact ⟨(hasSum_iff_tendsto_nat_of_summable_norm hp.norm).mpr hfiniteLim,hp.abs⟩

/-- Duhamel equality only almost everywhere in the terminal space variable
still identifies the actual density with one absolutely convergent series.
A single exceptional set at each fixed time covers every iteration. -/
theorem signedVolterra_solution_hasSum_ae
    (q g : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (hq : Measurable q) (hH : Measurable H)
    (T c D C : ℝ) (hc : 0<c) (hD : 0≤D) (hC : 0≤C)
    (hqb : ∀ u∈Ioc 0 T,∀ z,|q (u,z)|≤D*gaussianTimeKernel (1/2) u)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (heq : ∀ t∈Ioc 0 T,∀ᵐ y,q (t,y)=g (t,y)+signedVolterraAction q H (t,y))
    (t : ℝ) (ht : 0<t) (htT : t≤T) :
    ∀ᵐ y,HasSum (fun n=>signedVolterraIterate g H n (t,y)) (q (t,y)) ∧
      Summable (fun n=>|signedVolterraIterate g H n (t,y)|) := by
  have htel : ∀ᵐ y,∀ n,signedVolterraIterate g H n (t,y)=signedVolterraIterate q H n (t,y)-
      signedVolterraIterate q H (n+1) (t,y) :=
    ae_all_iff.mpr (fun n=>signedVolterraIterate_telescope_ae q g H hq hH T c D C hc hD hC hqb hHb heq n t ⟨ht,htT⟩)
  filter_upwards [htel] with y hy
  exact summable_remainder_differences _ _
    (signedVolterraIterate_summable q H hq hH T c D C hc hD hC hqb hHb t y ht htT) hy

theorem signedVolterra_solution_eq_Picard_ae
    (q : ℝ × ℝ → ℝ) (G H : SignedParabolicKernel) (hq : Measurable q) (hH : Measurable H)
    (T c D C x : ℝ) (hc : 0<c) (hD : 0≤D) (hC : 0≤C)
    (hqb : ∀ u∈Ioc 0 T,∀ z,|q (u,z)|≤D*gaussianTimeKernel (1/2) u)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (heq : ∀ t∈Ioc 0 T,∀ᵐ y,q (t,y)=G ((0,t),(x,y))+signedVolterraAction q H (t,y))
    (t : ℝ) (ht : 0<t) (htT : t≤T) :
    ∀ᵐ y,q (t,y)=signedPicardKernel G H ((0,t),(x,y)) := by
  filter_upwards [signedVolterra_solution_hasSum_ae q (fun w : ℝ × ℝ=>G ((0,w.1),(x,w.2))) H hq hH
    T c D C hc hD hC hqb hHb heq t ht htT] with y hy
  have hh := hy.1
  simp_rw [signedVolterraIterate_eq_Picard G H x] at hh
  exact hh.tsum_eq.symm

/-- Converts the usual scalar bound C(1+t^(-1/2)) into the normalized
Gamma budget used by the remainder theorem. -/
theorem scalar_density_bound_to_half_budget (q : ℝ × ℝ → ℝ) (T D : ℝ) (hD : 0≤D)
    (hb : ∀ t∈Ioc 0 T,∀ y,|q (t,y)|≤D*(1+(Real.sqrt t)⁻¹)) :
    ∀ t∈Ioc 0 T,∀ y,|q (t,y)|≤
      (Real.sqrt Real.pi*(D*(Real.sqrt T+1)))*gaussianTimeKernel (1/2) t := by
  intro t ht y
  have hs := Real.sqrt_pos.mpr ht.1
  have hS := Real.sqrt_le_sqrt ht.2
  have he : 1+(Real.sqrt t)⁻¹≤(Real.sqrt T+1)/Real.sqrt t := by
    apply (le_div_iff₀ hs).mpr
    have hne : Real.sqrt t≠0 := ne_of_gt hs
    field_simp
    linarith
  have heN : (Real.sqrt Real.pi*(D*(Real.sqrt T+1)))*gaussianTimeKernel (1/2) t=
      (D*(Real.sqrt T+1))/Real.sqrt t := by
    rw [gaussianTimeKernel_half,show (-1/2 : ℝ)=-(1/2) by norm_num,
      Real.rpow_neg ht.1.le,← Real.sqrt_eq_rpow]
    have hpi : Real.sqrt Real.pi≠0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp
  rw [heN]
  apply (hb t ht y).trans
  convert mul_le_mul_of_nonneg_left he hD using 1 <;> ring

end
end LSV
