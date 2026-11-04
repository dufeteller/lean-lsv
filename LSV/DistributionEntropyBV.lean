import LSV.ScalarPrimitiveWeakInequality

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Addition preserves bounded variation, with the usual variation bound. -/
theorem scalar_bv_add (f g : ℝ → ℝ) (s : Set ℝ)
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t => f t+g t) s := by
  have hv : eVariationOn (fun t => f t+g t) s ≤ eVariationOn f s+eVariationOn g s := by
    apply iSup_le
    rintro ⟨n,⟨u,hu,hs⟩⟩
    calc
      _ ≤ (∑ i ∈ Finset.range n, edist (f (u (i+1))) (f (u i)))+
          ∑ i ∈ Finset.range n, edist (g (u (i+1))) (g (u i)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i hi
        exact edist_add_add_le _ _ _ _
      _ ≤ _ := add_le_add (eVariationOn.sum_le hu hs) (eVariationOn.sum_le hu hs)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hg⟩) hv

/-- Distributional entropy inequality yields a right-continuous BV
representative and the integrated inequality at every pair of interior times.
Only local L1 data and the original nonnegative smooth tests are assumed. -/
theorem distribution_entropy_exists_BV_representative
    (E D : ℝ → ℝ) (u v a b : ℝ)
    (hua : u<a) (hab : a≤b) (hbv : b<v)
    (hD : IntervalIntegrable D volume u v)
    (hE : IntegrableOn E (Icc u v) volume)
    (hweak : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo u v →
      (∀ t, 0≤φ t) → -(∫ t, E t*deriv (φ : ℝ → ℝ) t) ≤ ∫ t, D t*φ t) :
    ∃ H : ℝ → ℝ, E =ᵐ[volume.restrict (Icc a b)] H ∧
      BoundedVariationOn H (Icc a b) ∧
      (∀ t∈Icc a b, ContinuousWithinAt H (Ici t) t) ∧
      (∀ s∈Icc a b, ∀ t∈Icc a b, s≤t → H t-H s ≤ ∫ x in s..t, D x) := by
  have huv : u<v := lt_of_lt_of_le hua (hab.trans hbv.le)
  let P := fun t => ∫ x in u..t, D x
  have hu : u∈uIcc u v := by rw [uIcc_of_le huv.le]; exact ⟨le_rfl,huv.le⟩
  have hP : AbsolutelyContinuousOnInterval P u v :=
    hD.absolutelyContinuousOnInterval_intervalIntegral hu
  have hPc : ContinuousOn P (Icc u v) := by simpa [uIcc_of_le huv.le] using hP.continuousOn
  have hPi : IntegrableOn P (Icc u v) volume := hPc.integrableOn_compact isCompact_Icc
  let u' := (u+a)/2
  let v' := (b+v)/2
  have hsub : Icc u' v' ⊆ Icc u v := by intro x hx; dsimp [u',v'] at hx; constructor <;> linarith [hx.1,hx.2]
  have hJ : Icc u' v' ⊆ Ioo u v := by intro x hx; dsimp [u',v'] at hx; constructor <;> linarith [hx.1,hx.2]
  obtain ⟨G,hG,hGr,hEG,hGb⟩ := local_distribution_antitone_representative
    (fun t => E t-P t) u v u' v' a b ((hE.sub hPi).mono_set hsub) hJ
    (by dsimp [u']; linarith) hab (by dsimp [v']; linarith)
    (entropy_primitive_correction_weak_tests E D u v huv hD hE hweak)
  have habsub : Icc a b ⊆ Icc u v := by intro x hx; exact ⟨hua.le.trans hx.1,hx.2.trans hbv.le⟩
  have hPB : BoundedVariationOn P (Icc a b) := by
    have hp := hP.boundedVariationOn
    rw [uIcc_of_le huv.le] at hp
    exact hp.mono habsub
  refine ⟨fun t => G t+P t,?_,scalar_bv_add G P (Icc a b) hGb hPB,?_,?_⟩
  · filter_upwards [hEG] with t ht
    change E t=G t+P t
    linarith
  · intro t ht
    have hti : t∈Ioo u v := ⟨hua.trans_le ht.1,ht.2.trans_lt hbv⟩
    exact (hGr t).add ((hPc.continuousAt (Icc_mem_nhds hti.1 hti.2)).continuousWithinAt)
  · intro s hs t ht hst
    have hsu : s∈uIcc u v := by simpa [uIcc_of_le huv.le] using habsub hs
    have htu : t∈uIcc u v := by simpa [uIcc_of_le huv.le] using habsub ht
    have hi := intervalIntegral.integral_interval_sub_left
      (hD.mono_set (uIcc_subset_uIcc_left htu)) (hD.mono_set (uIcc_subset_uIcc_left hsu))
    have hm := hG hst
    change (∫ x in u..t, D x)-(∫ x in u..s, D x)=_ at hi
    dsimp [P]
    linarith

/-- Dissipation form of the same result: neither BV nor the integrated
energy inequality is an input. No sign or coercivity assumption is needed. -/
theorem distribution_energy_exists_BV_representative
    (E A f : ℝ → ℝ) (u v a b c : ℝ)
    (hua : u<a) (hab : a≤b) (hbv : b<v)
    (hA : IntervalIntegrable A volume u v)
    (hf : IntervalIntegrable f volume u v)
    (hE : IntegrableOn E (Icc u v) volume)
    (hweak : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo u v →
      (∀ t, 0≤φ t) → -(∫ t, E t*deriv (φ : ℝ → ℝ) t) ≤
        ∫ t, (f t-c*A t)*φ t) :
    ∃ H : ℝ → ℝ, E =ᵐ[volume.restrict (Icc a b)] H ∧
      BoundedVariationOn H (Icc a b) ∧
      (∀ t∈Icc a b, ContinuousWithinAt H (Ici t) t) ∧
      (∀ s∈Icc a b, ∀ t∈Icc a b, s≤t →
        H t-H s+c*(∫ x in s..t, A x) ≤ ∫ x in s..t, f x) := by
  obtain ⟨H,he,hBV,hr,hi⟩ := distribution_entropy_exists_BV_representative
    E (fun t => f t-c*A t) u v a b hua hab hbv (hf.sub (hA.const_mul c)) hE hweak
  refine ⟨H,he,hBV,hr,?_⟩
  intro s hs t ht hst
  have huv : u≤v := by linarith
  have hsu : s∈uIcc u v := by rw [uIcc_of_le huv]; constructor <;> linarith [hs.1,hs.2]
  have htu : t∈uIcc u v := by rw [uIcc_of_le huv]; constructor <;> linarith [ht.1,ht.2]
  have ha := hA.mono_set (uIcc_subset_uIcc hsu htu)
  have hff := hf.mono_set (uIcc_subset_uIcc hsu htu)
  have hh := hi s hs t ht hst
  rw [intervalIntegral.integral_sub hff (ha.const_mul c),intervalIntegral.integral_const_mul] at hh
  linarith

/-- The distributional estimates of an approximation family produce BV
representatives for every index, on the same compact time interval. -/
theorem approximation_energy_BV_representatives
    (E A f : ℕ → ℝ → ℝ) (u v a b c : ℝ)
    (hua : u<a) (hab : a≤b) (hbv : b<v)
    (hA : ∀ n, IntervalIntegrable (A n) volume u v)
    (hf : ∀ n, IntervalIntegrable (f n) volume u v)
    (hE : ∀ n, IntegrableOn (E n) (Icc u v) volume)
    (hweak : ∀ n (φ : scalarCompactTests), tsupport (φ : ℝ → ℝ) ⊆ Ioo u v →
      (∀ t, 0≤φ t) → -(∫ t, E n t*deriv (φ : ℝ → ℝ) t)+c*(∫ t, A n t*φ t) ≤
        ∫ t, f n t*φ t) :
    ∃ H : ℕ → ℝ → ℝ, ∀ n,
      E n =ᵐ[volume.restrict (Icc a b)] H n ∧
      BoundedVariationOn (H n) (Icc a b) ∧
      (∀ t∈Icc a b, ContinuousWithinAt (H n) (Ici t) t) ∧
      (∀ s∈Icc a b, ∀ t∈Icc a b, s≤t →
        H n t-H n s+c*(∫ x in s..t, A n x) ≤ ∫ x in s..t, f n x) := by
  choose H hH using fun n => distribution_energy_exists_BV_representative
    (E n) (A n) (f n) u v a b c hua hab hbv (hA n) (hf n) (hE n) (by
      intro φ hs hp
      have huv : u≤v := by linarith
      have hAi : IntegrableOn (A n) (Icc u v) volume := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp (hA n)
      have hfi : IntegrableOn (f n) (Icc u v) volume := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp (hf n)
      have hAt := scalar_integrable_supported_product (A n) u v hAi φ hs
      have hft := scalar_integrable_supported_product (f n) u v hfi φ hs
      have heq : (∫ t, (f n t-c*A n t)*φ t)=
          (∫ t, f n t*φ t)-c*(∫ t, A n t*φ t) := by
        simp_rw [sub_mul,mul_assoc]
        rw [integral_sub hft (hAt.const_mul c),integral_const_mul]
      rw [heq]
      linarith [hweak n φ hs hp])
  exact ⟨H,hH⟩
end
end LSV
