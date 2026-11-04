import LSV.ScalarPolygonalMoments

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarPolygonal_cell (N k : ℕ) (hk : k<N) (h : ℝ) (hh : 0<h)
    (s : ℝ) (hs : (k:ℝ)*h≤s) (hs' : s≤((k:ℝ)+1)*h) (z : ℕ → ℝ) :
    scalarPolygonal N h z s-z k=(s/h-k)*(z (k+1)-z k) := by
  have hlo : (k:ℝ)≤s/h := (le_div_iff₀ hh).mpr hs
  have hup : s/h≤(k:ℝ)+1 := (div_le_iff₀ hh).mpr hs'
  have he := scalarPolygonal_sub N h z ((k:ℝ)*h) s
  rw [scalarPolygonal_grid N k (Nat.le_of_lt hk) h hh.ne' z] at he
  rw [he]
  rw [Finset.sum_eq_single k]
  · rw [mul_div_cancel_right₀ _ hh.ne',scalarGridRamp_at_nat]
    simp only [lt_self_iff_false,ite_false,sub_zero]
    rw [scalarGridRamp,max_eq_right (sub_nonneg.mpr hlo),min_eq_right (by linarith)]
  · intro j hj hjk
    rw [mul_div_cancel_right₀ _ hh.ne',scalarGridRamp_at_nat]
    rcases lt_or_gt_of_ne hjk with hjk|hkj
    · have hle : (j:ℝ)+1≤k := by exact_mod_cast hjk
      simp only [hjk,ite_true]
      have h1 : scalarGridRamp j (s/h)=1 := by
        unfold scalarGridRamp
        rw [max_eq_right (by linarith),min_eq_left (by linarith)]
      simp [h1]
    · have hle : (k:ℝ)+1≤j := by exact_mod_cast hkj
      simp only [show ¬j<k by omega,ite_false]
      have h0 : scalarGridRamp j (s/h)=0 := by
        simp [scalarGridRamp,max_eq_left (by linarith : s/h-(j:ℝ)≤0)]
      simp [h0]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hk)).elim

theorem scalarPolygonal_cell_bound (N k : ℕ) (hk : k<N) (h : ℝ) (hh : 0<h)
    (s : ℝ) (hs : (k:ℝ)*h≤s) (hs' : s≤((k:ℝ)+1)*h) (z : ℕ → ℝ) :
    |scalarPolygonal N h z s-z k|≤|z (k+1)-z k| := by
  rw [scalarPolygonal_cell N k hk h hh s hs hs' z,abs_mul]
  have hlo : (k:ℝ)≤s/h := (le_div_iff₀ hh).mpr hs
  have hup : s/h≤(k:ℝ)+1 := (div_le_iff₀ hh).mpr hs'
  rw [abs_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

theorem scalarPolygonal_cell_coefficient_error (a : ℝ × ℝ → ℝ)
    (ha : Measurable a) (A : ℝ) (haB : ∀ sx,|a sx|≤A)
    (K : ℝ≥0) (hLip : ∀ᵐ s ∂volume,LipschitzWith K (fun x=>a (s,x)))
    (N k : ℕ) (hk : k<N) (h : ℝ) (hh : 0<h) (z : ℕ → ℝ) :
    |(∫ s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),a (s,scalarPolygonal N h z s))-
      (∫ s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),a (s,z k))|≤
      h*(K:ℝ)*|z (k+1)-z k| := by
  have hi (f : ℝ → ℝ) (hf : Measurable f) :
      IntegrableOn (fun s=>a (s,f s)) (Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h)) := by
    apply Integrable.mono' (integrable_const A)
      ((ha.comp (measurable_id.prodMk hf)).aestronglyMeasurable)
    exact ae_of_all _ (fun s=>haB (s,f s))
  have hpoly : Measurable (scalarPolygonal N h z) :=
    ((scalarPolygonal_joint_continuous N h).comp (continuous_const.prodMk continuous_id)).measurable
  rw [← integral_sub (hi _ hpoly) (hi _ measurable_const),← Real.norm_eq_abs]
  have hb : ∀ᵐ s ∂volume.restrict (Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h)),
      ‖a (s,scalarPolygonal N h z s)-a (s,z k)‖≤(K:ℝ)*|z (k+1)-z k| := by
    filter_upwards [hLip.filter_mono (ae_restrict_le (s:=Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h))),
      ae_restrict_mem measurableSet_Ioc] with s hs hst
    have he := (hs.dist_le_mul (scalarPolygonal N h z s) (z k)).trans
      (mul_le_mul_of_nonneg_left (scalarPolygonal_cell_bound N k hk h hh s hst.1.le hst.2 z)
        K.coe_nonneg)
    simpa only [Real.norm_eq_abs,Real.dist_eq] using he
  have hn := norm_integral_le_of_norm_le_const hb
  have hlen : ((k:ℝ)+1)*h-(k:ℝ)*h=h := by ring
  simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,hlen,
    ENNReal.toReal_ofReal hh.le] at hn
  exact hn.trans_eq (by ring)

end
end LSV
