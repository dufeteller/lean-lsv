import LSV.WeightedProducts
import LSV.MarginalConvergence

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- H on the expanding domains: only the same moment of order s>1 is used;
the fields k_n and d_n need not be uniformly bounded. -/
theorem whole_space_H_L1 (pn kn dn : ℕ → Ω → ℝ) (p k d : Ω → ℝ) (s C : ℝ)
    (hs : 1 < s) (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (hk : ∀ n, AEStronglyMeasurable (kn n) μ) (hd : ∀ n, AEStronglyMeasurable (dn n) μ)
    (hkl : AEStronglyMeasurable k μ) (hdl : AEStronglyMeasurable d μ)
    (hpp : ∀ n, ∀ᵐ x ∂μ, 0 ≤ pn n x)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => pn n x) atTop (𝓝 (p x)))
    (hkt : ∀ᵐ x ∂μ, Tendsto (fun n => kn n x) atTop (𝓝 (k x)))
    (hdt : ∀ᵐ x ∂μ, Tendsto (fun n => dn n x) atTop (𝓝 (d x)))
    (hm : ∀ n, Integrable (fun x => |(kn n x)^2+(dn n x)^2|^s*pn n x) μ)
    (hb : ∀ n, (∫ x, |(kn n x)^2+(dn n x)^2|^s*pn n x ∂μ) ≤ C)
    (hL1 : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => ((k x)^2+(d x)^2)*p x) μ ∧
    Tendsto (fun n => ∫ x, |((kn n x)^2+(dn n x)^2)*pn n x-((k x)^2+(d x)^2)*p x| ∂μ)
      atTop (𝓝 0) := by
  apply weighted_products_L1 pn (fun n x => (kn n x)^2+(dn n x)^2) p
    (fun x => (k x)^2+(d x)^2) s C hs hpn hp
    (fun n => ((hk n).pow 2).add ((hd n).pow 2)) ((hkl.pow 2).add (hdl.pow 2)) hpp hpt
  · filter_upwards [hkt,hdt] with x hx hy
    exact (hx.pow 2).add (hy.pow 2)
  · exact hm
  · exact hb
  · exact hL1

/-- H_x on the whole space, under the calibrated density F=wp. The
conditional mean n is allowed to depend on the approximate joint law. -/
theorem whole_space_Hx_L1 (Fn an Ln nn : ℕ → Ω → ℝ) (F a L n : Ω → ℝ) (s C : ℝ)
    (hs : 1 < s) (hFn : ∀ i, Integrable (Fn i) μ) (hF : Integrable F μ)
    (hms : ∀ i, AEStronglyMeasurable (an i) μ ∧ AEStronglyMeasurable (Ln i) μ ∧ AEStronglyMeasurable (nn i) μ)
    (hml : AEStronglyMeasurable a μ ∧ AEStronglyMeasurable L μ ∧ AEStronglyMeasurable n μ)
    (hpos : ∀ i, ∀ᵐ x ∂μ, 0 ≤ Fn i x)
    (hFt : ∀ᵐ x ∂μ, Tendsto (fun i => Fn i x) atTop (𝓝 (F x)))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => an i x) atTop (𝓝 (a x)) ∧
      Tendsto (fun i => Ln i x) atTop (𝓝 (L x)) ∧ Tendsto (fun i => nn i x) atTop (𝓝 (n x)))
    (hm : ∀ i, Integrable (fun x => |an i x*(Ln i x-nn i x)^2|^s*Fn i x) μ)
    (hb : ∀ i, (∫ x, |an i x*(Ln i x-nn i x)^2|^s*Fn i x ∂μ) ≤ C)
    (hL1 : Tendsto (fun i => ∫ x, |Fn i x-F x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => (a x*(L x-n x)^2)*F x) μ ∧
    Tendsto (fun i => ∫ x, |(an i x*(Ln i x-nn i x)^2)*Fn i x-(a x*(L x-n x)^2)*F x| ∂μ)
      atTop (𝓝 0) := by
  apply weighted_products_L1 Fn (fun i x => an i x*(Ln i x-nn i x)^2) F
    (fun x => a x*(L x-n x)^2) s C hs hFn hF
    (fun i => (hms i).1.mul (((hms i).2.1.sub (hms i).2.2).pow 2))
    (hml.1.mul ((hml.2.1.sub hml.2.2).pow 2)) hpos hFt
  · filter_upwards [ht] with x hx
    exact hx.1.mul ((hx.2.1.sub hx.2.2).pow 2)
  · exact hm
  · exact hb
  · exact hL1

/-- q_n K_n^r converges using the book's moment of order r*s, with any s>1.
Thus r+ζ suffices by taking s=(r+ζ)/r; no integer or second moment is imposed. -/
theorem whole_space_K_power_L1 (qn Kn : ℕ → Ω → ℝ) (q K : Ω → ℝ) (r s C : ℝ)
    (hr : 0 < r) (hs : 1 < s)
    (hqn : ∀ n, Integrable (qn n) μ) (hq : Integrable q μ)
    (hKn : ∀ n, AEStronglyMeasurable (Kn n) μ) (hK : AEStronglyMeasurable K μ)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ qn n x) (hKpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ Kn n x)
    (hqt : ∀ᵐ x ∂μ, Tendsto (fun n => qn n x) atTop (𝓝 (q x)))
    (hKt : ∀ᵐ x ∂μ, Tendsto (fun n => Kn n x) atTop (𝓝 (K x)))
    (hm : ∀ n, Integrable (fun x => (Kn n x)^(r*s)*qn n x) μ)
    (hb : ∀ n, (∫ x, (Kn n x)^(r*s)*qn n x ∂μ) ≤ C)
    (hL1 : Tendsto (fun n => ∫ x, |qn n x-q x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => (K x)^r*q x) μ ∧
    Tendsto (fun n => ∫ x, |(Kn n x)^r*qn n x-(K x)^r*q x| ∂μ) atTop (𝓝 0) := by
  have he (n : ℕ) : (fun x => |(Kn n x)^r|^s*qn n x) =ᵐ[μ]
      (fun x => (Kn n x)^(r*s)*qn n x) := by
    filter_upwards [hKpos n] with x hx
    rw [abs_of_nonneg (Real.rpow_nonneg hx r),← Real.rpow_mul hx]
  apply weighted_products_L1 qn (fun n x => (Kn n x)^r) q (fun x => (K x)^r) s C hs hqn hq
    (fun n => (Real.continuous_rpow_const (le_of_lt hr)).comp_aestronglyMeasurable (hKn n))
    ((Real.continuous_rpow_const (le_of_lt hr)).comp_aestronglyMeasurable hK) hpos hqt
    (hKt.mono (fun x hx => hx.rpow_const (Or.inr (le_of_lt hr))))
    (fun n => (hm n).congr (he n).symm)
    (fun n => by rw [integral_congr_ae (he n)]; exact hb n) hL1

/-- Nonlinear time source B^(1/h): on a finite time interval, its L¹
convergence follows from the same uniform integral bound on B and a.e.
convergence. No higher moment of B or lower bound on B is required. -/
theorem root_time_source_L1 [IsFiniteMeasure μ]
    (Bn : ℕ → Ω → ℝ) (B : Ω → ℝ) (h C : ℝ) (hh : 1 < h)
    (hBn : ∀ n, Integrable (Bn n) μ) (hB : AEStronglyMeasurable B μ)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ Bn n x)
    (hb : ∀ n, (∫ x, Bn n x ∂μ) ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => Bn n x) atTop (𝓝 (B x))) :
    Integrable (fun x => (B x)^(1/h)) μ ∧
    Tendsto (fun n => ∫ x, |(Bn n x)^(1/h)-(B x)^(1/h)| ∂μ) atTop (𝓝 0) := by
  have hhp : 0 < h := by linarith
  have hinv : 0 ≤ 1/h := le_of_lt (div_pos zero_lt_one hhp)
  have he (n : ℕ) : (fun x => |(Bn n x)^(1/h)|^h*(1:ℝ)) =ᵐ[μ] Bn n := by
    filter_upwards [hpos n] with x hx
    rw [mul_one,abs_of_nonneg (Real.rpow_nonneg hx _),← Real.rpow_mul hx,
      one_div_mul_cancel (ne_of_gt hhp),Real.rpow_one]
  have hw := weighted_products_L1 (μ := μ) (fun _ _ => (1:ℝ))
    (fun n x => (Bn n x)^(1/h)) (fun _ => (1:ℝ)) (fun x => (B x)^(1/h)) h C hh
    (fun _ => integrable_const 1) (integrable_const 1)
    (fun n => (Real.continuous_rpow_const hinv).comp_aestronglyMeasurable (hBn n).aestronglyMeasurable)
    ((Real.continuous_rpow_const hinv).comp_aestronglyMeasurable hB)
    (fun _ => Eventually.of_forall (fun _ => zero_le_one))
    (Eventually.of_forall (fun _ => tendsto_const_nhds))
    (ht.mono (fun x hx => hx.rpow_const (Or.inr hinv)))
    (fun n => (hBn n).congr (he n).symm)
    (fun n => by rw [integral_congr_ae (he n)]; exact hb n)
    (by simp only [sub_self,abs_zero,integral_zero]; exact tendsto_const_nhds)
  simpa only [mul_one] using hw

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {κ : Measure X} {ν : Measure Y} [SFinite κ] [SFinite ν]

/-- Converts any of the preceding weighted source limits to the actual
L¹-in-time convergence of its spatial integral. -/
theorem weighted_source_time_L1 (pn hn : ℕ → X × Y → ℝ) (p h : X × Y → ℝ) (s C : ℝ)
    (hs : 1 < s) (hpn : ∀ n, Integrable (pn n) (κ.prod ν)) (hp : Integrable p (κ.prod ν))
    (hhn : ∀ n, AEStronglyMeasurable (hn n) (κ.prod ν)) (hh : AEStronglyMeasurable h (κ.prod ν))
    (hpp : ∀ n, ∀ᵐ x ∂κ.prod ν, 0 ≤ pn n x)
    (hpae : ∀ᵐ x ∂κ.prod ν, Tendsto (fun n => pn n x) atTop (𝓝 (p x)))
    (hhae : ∀ᵐ x ∂κ.prod ν, Tendsto (fun n => hn n x) atTop (𝓝 (h x)))
    (hm : ∀ n, Integrable (fun x => |hn n x|^s*pn n x) (κ.prod ν))
    (hb : ∀ n, (∫ x, |hn n x|^s*pn n x ∂κ.prod ν) ≤ C)
    (hL1 : Tendsto (fun n => ∫ x, |pn n x-p x| ∂κ.prod ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, |(∫ y, hn n (t,y)*pn n (t,y) ∂ν)-
      (∫ y, h (t,y)*p (t,y) ∂ν)| ∂κ) atTop (𝓝 0) := by
  have hw := weighted_products_L1 pn hn p h s C hs hpn hp hhn hh hpp hpae hhae hm hb hL1
  exact marginal_L1_tendsto (fun n x => hn n x*pn n x) (fun x => h x*p x)
    (fun n => integrable_weighted_of_moment (pn n) (hn n) s hs (hpn n) (hhn n) (hpp n) (hm n)) hw.1 hw.2

end
end LSV
