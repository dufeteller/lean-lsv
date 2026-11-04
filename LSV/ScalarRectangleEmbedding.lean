import LSV.ScalarIntervalEmbedding

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Integrating the one-dimensional point estimate in the other variable.
Lebesgue measure on the period is not normalized. -/
theorem scalar_integrated_space_value_bound (T L : ℝ) (hL : 0<L)
    (F Fx : ℝ × ℝ → ℝ) (hF : Continuous F) (hFx : Continuous Fx)
    (hd : ∀ t, ∀ x∈Ioo 0 L, HasDerivAt (fun y => F (t,y)) (Fx (t,x)) x)
    (x : ℝ) (hx : x∈Icc 0 L) :
    (∫ t in Icc 0 T, |F (t,x)|)≤
      (∫ t in Icc 0 T, ∫ y in Icc 0 L, |F (t,y)|)/L+
      (∫ t in Icc 0 T, ∫ y in Icc 0 L, |Fx (t,y)|) := by
  have hI := continuous_parametric_integral_of_continuous
    (μ := volume) (s := Icc 0 L) (f := fun t y => |F (t,y)|) hF.abs isCompact_Icc
  have hJ := continuous_parametric_integral_of_continuous
    (μ := volume) (s := Icc 0 L) (f := fun t y => |Fx (t,y)|) hFx.abs isCompact_Icc
  have h := integral_mono (μ := volume.restrict (Icc 0 T))
    (hF.abs.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc
    ((hI.div_const L).add hJ).integrableOn_Icc
    (fun t => scalar_interval_value_bound L hL (fun y => F (t,y)) (fun y => Fx (t,y))
      (hF.comp (continuous_const.prodMk continuous_id))
      (hFx.comp (continuous_const.prodMk continuous_id)) (hd t) x hx)
  simp only [Pi.add_apply,Function.comp_apply,id_eq] at h
  rwa [integral_add (hI.div_const L).integrableOn_Icc hJ.integrableOn_Icc,integral_div] at h

/-- A closed-rectangle point estimate from the four mixed L1 norms.
Time derivatives are needed only in the open interval; hence the bound also
controls the actual initial and terminal traces of continuous regularizations. -/
theorem scalar_rectangle_value_bound (T L : ℝ) (hT : 0<T) (hL : 0<L)
    (F Fx Ft Ftx : ℝ × ℝ → ℝ)
    (hF : Continuous F) (hFx : Continuous Fx) (hFt : Continuous Ft) (hFtx : Continuous Ftx)
    (hx : ∀ t, ∀ x∈Ioo 0 L, HasDerivAt (fun y => F (t,y)) (Fx (t,x)) x)
    (ht : ∀ x, ∀ t∈Ioo 0 T, HasDerivAt (fun s => F (s,x)) (Ft (t,x)) t)
    (htx : ∀ t, ∀ x∈Ioo 0 L, HasDerivAt (fun y => Ft (t,y)) (Ftx (t,x)) x)
    (t x : ℝ) (htm : t∈Icc 0 T) (hxm : x∈Icc 0 L) :
    |F (t,x)|≤
      ((∫ s in Icc 0 T, ∫ y in Icc 0 L, |F (s,y)|)/L+
       (∫ s in Icc 0 T, ∫ y in Icc 0 L, |Fx (s,y)|))/T+
      (∫ s in Icc 0 T, ∫ y in Icc 0 L, |Ft (s,y)|)/L+
      (∫ s in Icc 0 T, ∫ y in Icc 0 L, |Ftx (s,y)|) := by
  have h₀ := scalar_interval_value_bound T hT (fun s => F (s,x)) (fun s => Ft (s,x))
    (hF.comp (continuous_id.prodMk continuous_const))
    (hFt.comp (continuous_id.prodMk continuous_const)) (ht x) t htm
  have h₁ := scalar_integrated_space_value_bound T L hL F Fx hF hFx hx x hxm
  have h₂ := scalar_integrated_space_value_bound T L hL Ft Ftx hFt hFtx htx x hxm
  have h₃ := div_le_div_of_nonneg_right h₁ hT.le
  linarith

/-- Coarse L1 control by a square integral on a rectangle, with its exact area. -/
theorem scalar_rectangle_abs_le_square (T L : ℝ) (hT : 0≤T) (hL : 0≤L)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    (∫ t in Icc 0 T, ∫ x in Icc 0 L, |F (t,x)|)≤
      T*L+(∫ t in Icc 0 T, ∫ x in Icc 0 L, (F (t,x))^2) := by
  have hI := continuous_parametric_integral_of_continuous
    (μ := volume) (s := Icc 0 L) (f := fun t y => |F (t,y)|) hF.abs isCompact_Icc
  have hJ := continuous_parametric_integral_of_continuous
    (μ := volume) (s := Icc 0 L) (f := fun t y => (F (t,y))^2)
    (show Continuous (fun tx : ℝ × ℝ => (F tx)^2) from hF.pow 2) isCompact_Icc
  have h := integral_mono (μ := volume.restrict (Icc 0 T)) hI.integrableOn_Icc
    (continuous_const.add hJ).integrableOn_Icc
    (fun t => scalar_abs_integral_le_square L hL (fun x => F (t,x))
      (hF.comp (continuous_const.prodMk continuous_id)))
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const L) hJ.integrableOn_Icc] at h
  simpa [hT] using h

end
end LSV
