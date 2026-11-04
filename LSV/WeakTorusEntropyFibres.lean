import LSV.GlobalDistributionBV
import LSV.ScalarW11Pointwise

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An integrable distributional derivative determines genuine increments of
one representative. Neither continuity of the density nor a chosen primitive
is an input. -/
theorem weak_interval_representative_increments (F D : ℝ → ℝ) (l r : ℝ)
    (hlr : l<r) (hF : IntegrableOn F (Icc l r)) (hD : IntegrableOn D (Icc l r))
    (hw : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
      -(∫ t, F t*deriv (φ : ℝ → ℝ) t)=∫ t, D t*φ t) :
    ∃ H : ℝ → ℝ, F =ᵐ[volume.restrict (Ioo l r)] H ∧
      ∀ s∈Ioo l r, ∀ t∈Ioo l r, s≤t → H t-H s=∫ x in s..t,D x := by
  have hFi : ∀ u v, l<u → u≤v → v<r → IntegrableOn F (Icc u v) := by
    intro u v hu _ hv
    exact hF.mono_set (fun x hx => ⟨hu.le.trans hx.1,hx.2.trans hv.le⟩)
  have hDi : ∀ u v, l<u → u≤v → v<r → IntervalIntegrable D volume u v := by
    intro u v hu huv hv
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
      (hD.mono_set (fun x hx => ⟨hu.le.trans hx.1,hx.2.trans hv.le⟩))
  obtain ⟨H,he,_,hrH,hinc⟩ := distribution_entropy_global_BV F D l r hlr hFi hDi
    (fun φ hs _ => (hw φ hs).le)
  obtain ⟨G,ge,_,hrG,ginc⟩ := distribution_entropy_global_BV (fun x => -F x)
    (fun x => -D x) l r hlr
    (fun u v hu huv hv => (hFi u v hu huv hv).neg)
    (fun u v hu huv hv => (hDi u v hu huv hv).neg) (by
      intro φ hs _
      simp only [neg_mul,integral_neg]
      linarith [hw φ hs])
  have hid : ∀ x∈Ioo l r,H x = -G x := by
    intro x hx
    let u := (l+x)/2
    let v := (x+r)/2
    have hu : l<u := by dsimp [u]; linarith [hx.1]
    have hv : v<r := by dsimp [v]; linarith [hx.2]
    have hux : u≤x := by dsimp [u]; linarith [hx.1]
    have hxv : x<v := by dsimp [v]; linarith [hx.2]
    have hs : Icc u v ⊆ Ioo l r := fun y hy => ⟨hu.trans_le hy.1,hy.2.trans_lt hv⟩
    have hh : H =ᵐ[volume.restrict (Icc u v)] (fun y => -G y) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hs he,
        ae_restrict_of_ae_restrict_of_subset hs ge] with y hy hz
      linarith
    exact right_continuous_representative_unique H (fun y => -G y) u v x ⟨hux,hxv⟩
      hh (hrH x hx) (hrG x hx).neg
  refine ⟨H,he,?_⟩
  intro s hs t ht hst
  have hp := hinc s hs t ht hst
  have hn := ginc s hs t ht hst
  rw [intervalIntegral.integral_neg] at hn
  rw [hid s hs,hid t ht] at hp ⊢
  linarith

/-- The one-dimensional W1,1 bound holds almost everywhere for an L1
function with only a weak derivative. Its constant is the integral of the
actual derivative; no smoothness or pointwise representative is assumed. -/
theorem weak_interval_W11_bound (F D : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hF : IntegrableOn F (Icc 0 L)) (hD : IntegrableOn D (Icc 0 L))
    (hw : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 L →
      -(∫ t,F t*deriv (φ : ℝ → ℝ) t)=∫ t,D t*φ t) :
    ∀ᵐ x ∂volume.restrict (Icc 0 L),
      F x≤(∫ y in Icc 0 L,F y)/L+(∫ y in Icc 0 L,|D y|) := by
  obtain ⟨H,he,hi⟩ := weak_interval_representative_increments F D 0 L hL hF hD hw
  have hDi : IntervalIntegrable D volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hD
  have hDe : ∀ s∈Ioo 0 L, ∀ t∈Ioo 0 L,s≤t →
      |∫ x in s..t,D x|≤∫ x in Icc 0 L,|D x| := by
    intro s hs t ht hst
    have habs := intervalIntegral.norm_integral_le_abs_integral_norm (f:=D) (a:=s) (b:=t) (μ:=volume)
    have hsub : uIoc s t ⊆ uIoc (0:ℝ) L := by
      rw [uIoc_of_le hst,uIoc_of_le hL.le]
      exact fun x hx => ⟨hs.1.trans hx.1,hx.2.trans ht.2.le⟩
    have hm := intervalIntegral.abs_integral_mono_interval hsub
      (ae_of_all _ (fun x => abs_nonneg (D x))) hDi.abs
    have hnon : 0≤∫ x in (0:ℝ)..L,|D x| :=
      intervalIntegral.integral_nonneg hL.le (fun _ _ => abs_nonneg _)
    rw [abs_of_nonneg hnon,intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc] at hm
    have hb : |∫ x in s..t,D x| ≤ |∫ x in s..t, abs (D x)| := by
      simpa only [Real.norm_eq_abs] using habs
    exact hb.trans hm
  have hb : ∀ x∈Ioo 0 L,∀ y∈Ioo 0 L,H x≤H y+∫ z in Icc 0 L,|D z| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · have hh := hi x hx y hy hxy
      have hd := hDe x hx y hy hxy
      linarith [(abs_le.mp hd).1]
    · have hh := hi y hy x hx hyx
      have hd := hDe y hy x hx hyx
      linarith [(abs_le.mp hd).2]
  have hecc : F =ᵐ[volume.restrict (Icc 0 L)] H := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using he
  have hmem : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) L),x∈Ioo 0 L := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hecc,hmem] with x hx hxmem
  have hpoint : ∀ᵐ y ∂volume.restrict (Icc (0:ℝ) L),
      F x≤F y+∫ z in Icc 0 L,|D z| := by
    filter_upwards [hecc,hmem] with y hy hymem
    rw [hx,hy]
    exact hb x hxmem y hymem
  have hbint := integral_mono_ae (integrable_const (F x)) (hF.add (integrable_const _)) hpoint
  simp only [Pi.add_apply] at hbint
  rw [integral_add hF (integrable_const _)] at hbint
  have hc (c : ℝ) : (∫ _y in Icc (0:ℝ) L,c)=L*c := by
    rw [integral_const]
    simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hL.le]
  rw [hc,hc] at hbint
  have hdiv : (∫ y in Icc (0:ℝ) L,F y)+L*(∫ y in Icc 0 L,|D y|)=
      ((∫ y in Icc 0 L,F y)/L+(∫ y in Icc 0 L,|D y|))*L := by
    field_simp
  rw [hdiv] at hbint
  nlinarith [hbint]

end
end LSV
