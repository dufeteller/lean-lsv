import LSV.GaussianVolterraRemainder

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Values at time zero and at the upper time endpoint do not affect a
Volterra action. No integrability premise is needed for this equality. -/
theorem signedVolterraAction_congr_positive
    (f g : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (t y : ℝ) (ht : 0<t)
    (he : ∀ u∈Ioo 0 t,∀ z,f (u,z)=g (u,z)) :
    signedVolterraAction f H (t,y)=signedVolterraAction g H (t,y) := by
  apply intervalIntegral.integral_congr_uIoo
  intro u hu
  rw [uIoo_of_le ht.le] at hu
  apply integral_congr_ae
  exact ae_of_all _ (fun z=>by dsimp only; rw [he u hu z])

/-- Linearity is used only after integrability of the two actual products
has been proved. -/
theorem signedVolterraAction_sub
    (f g : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (t y : ℝ) (ht : 0<t)
    (hf : Integrable (fun z : ℝ × ℝ=>f z*H ((z.1,t),(z.2,y)))
      ((volume.restrict (Ioc 0 t)).prod volume))
    (hg : Integrable (fun z : ℝ × ℝ=>g z*H ((z.1,t),(z.2,y)))
      ((volume.restrict (Ioc 0 t)).prod volume)) :
    signedVolterraAction (fun z=>f z-g z) H (t,y)=
      signedVolterraAction f H (t,y)-signedVolterraAction g H (t,y) := by
  have hi : Integrable (fun z : ℝ × ℝ=>(f z-g z)*H ((z.1,t),(z.2,y)))
      ((volume.restrict (Ioc 0 t)).prod volume) := by
    apply (hf.sub hg).congr
    exact ae_of_all _ (fun z=>by dsimp only [Pi.sub_apply]; ring)
  unfold signedVolterraAction
  rw [intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_of_le ht.le,← integral_prod _ hi,← integral_prod _ hf,← integral_prod _ hg]
  simpa only [sub_mul] using integral_sub hf hg

/-- Finite Duhamel telescoping for the true remainder. The input q has
only a spatially uniform t^(-1/2) budget; no Gaussian bound on q, initial
moment, or a priori convergence is required. -/
theorem signedVolterraIterate_telescope
    (q g : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (hq : Measurable q) (hH : Measurable H)
    (T c D C : ℝ) (hc : 0<c) (hD : 0≤D) (hC : 0≤C)
    (hqb : ∀ u∈Ioc 0 T,∀ z,|q (u,z)|≤D*gaussianTimeKernel (1/2) u)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (heq : ∀ t∈Ioc 0 T,∀ y,q (t,y)=g (t,y)+signedVolterraAction q H (t,y))
    (n : ℕ) : ∀ t∈Ioc 0 T,∀ y,
      signedVolterraIterate g H n (t,y)=signedVolterraIterate q H n (t,y)-
        signedVolterraIterate q H (n+1) (t,y) := by
  induction n with
  | zero =>
    intro t ht y
    have he := heq t ht y
    change g (t,y)=q (t,y)-signedVolterraAction q H (t,y)
    linarith
  | succ n hn =>
    intro t ht y
    have h₁ := signedVolterraIterate_product_integrable q H hq hH T c D C hc hD hC hqb hHb n t y ht.1 ht.2
    have h₂ := signedVolterraIterate_product_integrable q H hq hH T c D C hc hD hC hqb hHb (n+1) t y ht.1 ht.2
    change signedVolterraAction (signedVolterraIterate g H n) H (t,y)=_
    calc
      _ = signedVolterraAction (fun z=>signedVolterraIterate q H n z-
          signedVolterraIterate q H (n+1) z) H (t,y) := by
        apply signedVolterraAction_congr_positive _ _ H t y ht.1
        intro u hu z
        exact hn u ⟨hu.1,hu.2.le.trans ht.2⟩ z
      _ = signedVolterraAction (signedVolterraIterate q H n) H (t,y)-
          signedVolterraAction (signedVolterraIterate q H (n+1)) H (t,y) :=
        signedVolterraAction_sub _ _ H t y ht.1 h₁ h₂
      _ = _ := rfl

/-- A true solution of the Volterra equation equals the absolutely
convergent direct Picard series. The zero-remainder assertion is derived
from the Gamma convolution bounds. -/
theorem signedVolterra_solution_hasSum
    (q g : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (hq : Measurable q) (hH : Measurable H)
    (T c D C : ℝ) (hc : 0<c) (hD : 0≤D) (hC : 0≤C)
    (hqb : ∀ u∈Ioc 0 T,∀ z,|q (u,z)|≤D*gaussianTimeKernel (1/2) u)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (heq : ∀ t∈Ioc 0 T,∀ y,q (t,y)=g (t,y)+signedVolterraAction q H (t,y))
    (t y : ℝ) (ht : 0<t) (htT : t≤T) :
    HasSum (fun n=>signedVolterraIterate g H n (t,y)) (q (t,y)) ∧
      Summable (fun n=>|signedVolterraIterate g H n (t,y)|) := by
  have htel (n : ℕ) := signedVolterraIterate_telescope q g H hq hH T c D C hc hD hC hqb hHb heq n t ⟨ht,htT⟩ y
  have hrs := signedVolterraIterate_summable q H hq hH T c D C hc hD hC hqb hHb t y ht htT
  have hps : Summable (fun n=>signedVolterraIterate g H n (t,y)) :=
    (hrs.sub ((summable_nat_add_iff 1).mpr hrs)).congr (fun n=>(htel n).symm)
  have hfinite (n : ℕ) : (∑ i∈Finset.range n,signedVolterraIterate g H i (t,y))=
      q (t,y)-signedVolterraIterate q H n (t,y) := by
    induction n with
    | zero => simp [signedVolterraIterate]
    | succ n hn => rw [Finset.sum_range_succ,hn,htel n]; ring
  have hlim := (tendsto_const_nhds (x:=q (t,y)) (f:=atTop (α:=ℕ))).sub
    (signedVolterraIterate_tendsto_zero q H hq hH T c D C hc hD hC hqb hHb t y ht htT)
  have hfiniteLim : Tendsto (fun n=>∑ i∈Finset.range n,signedVolterraIterate g H i (t,y)) atTop (𝓝 (q (t,y))) := by
    simpa only [hfinite,sub_zero] using hlim
  exact ⟨(hasSum_iff_tendsto_nat_of_summable_norm hps.norm).mpr hfiniteLim,hps.abs⟩

theorem signedVolterraIterate_eq_Picard (G H : SignedParabolicKernel) (x : ℝ) (n : ℕ) :
    ∀ t y,signedVolterraIterate (fun w : ℝ × ℝ=>G ((0,w.1),(x,w.2))) H n (t,y)=
      signedParabolicPicard G H n ((0,t),(x,y)) := by
  induction n with
  | zero => intro t y; rfl
  | succ n hn =>
    intro t y
    change (∫ u in 0..t,∫ z,signedVolterraIterate (fun w : ℝ × ℝ=>G ((0,w.1),(x,w.2))) H n (u,z)*H ((u,t),(z,y)))=_
    simp_rw [hn]
    rfl

/-- Identification of a true transition density with the constructed
signed kernel, once the original Duhamel identity has been established. -/
theorem signedVolterra_solution_eq_Picard
    (q : ℝ × ℝ → ℝ) (G H : SignedParabolicKernel) (hq : Measurable q) (hH : Measurable H)
    (T c D C x : ℝ) (hc : 0<c) (hD : 0≤D) (hC : 0≤C)
    (hqb : ∀ u∈Ioc 0 T,∀ z,|q (u,z)|≤D*gaussianTimeKernel (1/2) u)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (heq : ∀ t∈Ioc 0 T,∀ y,q (t,y)=G ((0,t),(x,y))+signedVolterraAction q H (t,y))
    (t y : ℝ) (ht : 0<t) (htT : t≤T) :
    q (t,y)=signedPicardKernel G H ((0,t),(x,y)) := by
  have hh := (signedVolterra_solution_hasSum q (fun w : ℝ × ℝ=>G ((0,w.1),(x,w.2))) H hq hH
    T c D C hc hD hC hqb hHb heq t y ht htT).1
  simp_rw [signedVolterraIterate_eq_Picard G H x] at hh
  exact hh.tsum_eq.symm

end
end LSV
