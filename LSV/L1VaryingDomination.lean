import LSV.MollifierApproximation

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
namespace LSV

/-- Dominated convergence with real majorants that converge in L1.
The majorants need not be bounded by a single integrable function. -/
theorem L1_tendsto_of_varying_domination {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (fn gn : ℕ→X→ℝ) (f g : X→ℝ)
    (hfn : ∀n,Integrable (fn n) μ) (hgn : ∀n,Integrable (gn n) μ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hb : ∀n,∀ᵐx∂μ,|fn n x|≤gn n x) (hbf : ∀ᵐx∂μ,|f x|≤g x)
    (hp : ∀ᵐx∂μ,Tendsto (fun n=>fn n x) atTop (𝓝 (f x)))
    (hgl : Tendsto (fun n=>∫x,|gn n x-g x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫x,|fn n x-f x| ∂μ) atTop (𝓝 0) := by
  have hg0 : ∀ᵐx∂μ,0≤g x:=hbf.mono (fun x hx=>(abs_nonneg _).trans hx)
  let m : ℕ→X→ℝ:=fun n x=>min |fn n x-f x| (2*g x)
  have hm (n) : Integrable (m n) μ:=by
    apply (hg.const_mul 2).mono'
      (((hfn n).sub hf).abs.aemeasurable.min (hg.aemeasurable.const_mul 2)).aestronglyMeasurable
    filter_upwards [hg0] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (abs_nonneg _) (by positivity))]
    exact min_le_right _ _
  have hm0 : Tendsto (fun n=>∫x,m n x ∂μ) atTop (𝓝 0) := by
    have hh:=tendsto_integral_of_dominated_convergence (μ:=μ) (fun x=>2*g x)
      (fun n=>(hm n).aestronglyMeasurable) (hg.const_mul 2)
      (fun n=>by
        filter_upwards [hg0] with x hx
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (abs_nonneg _) (by positivity))]
        exact min_le_right _ _)
      (show ∀ᵐx∂μ,Tendsto (fun n=>m n x) atTop (𝓝 0) from by
        filter_upwards [hp,hg0] with x hx hgx
        simpa [m,min_eq_left (show (0:ℝ)≤2*g x by positivity)] using
          ((hx.sub (tendsto_const_nhds (x:=f x))).abs.min (tendsto_const_nhds (x:=2*g x))))
    simpa using hh
  apply squeeze_zero (fun n=>integral_nonneg (fun x=>abs_nonneg _)) _
    (show Tendsto (fun n=>(∫x,m n x ∂μ)+(∫x,|gn n x-g x| ∂μ)) atTop (𝓝 0) by
      simpa using hm0.add hgl)
  intro n
  have hdiff : Integrable (fun x=>|gn n x-g x|) μ:=((hgn n).sub hg).abs
  rw [←integral_add (hm n) hdiff]
  apply integral_mono_ae ((hfn n).sub hf).abs ((hm n).add ((hgn n).sub hg).abs)
  filter_upwards [hb n,hbf] with x hx hy
  have htri : |fn n x-f x|≤gn n x+g x:=
    (abs_sub _ _).trans (add_le_add hx hy)
  have hgg:=le_abs_self (gn n x-g x)
  change |fn n x-f x|≤min |fn n x-f x| (2*g x)+|gn n x-g x|
  by_cases hh : |fn n x-f x|≤2*g x
  · rw [min_eq_left hh];linarith [abs_nonneg (gn n x-g x)]
  · rw [min_eq_right (le_of_not_ge hh)];linarith

end LSV
