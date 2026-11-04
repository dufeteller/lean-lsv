import LSV.GlobalBVAtlas

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

def entropyTimeRadius (l r : ℝ) (n : ℕ) : ℝ := (r-l)/4*(1/((n:ℝ)+1))
def entropyTimeLeft (l r : ℝ) (n : ℕ) : ℝ := l+entropyTimeRadius l r n
def entropyTimeRight (l r : ℝ) (n : ℕ) : ℝ := r-entropyTimeRadius l r n

theorem entropyTimeRadius_bounds (l r : ℝ) (hlr : l<r) (n : ℕ) :
    0<entropyTimeRadius l r n ∧ entropyTimeRadius l r n ≤ (r-l)/4 := by
  have hn : (1:ℝ)≤(n:ℝ)+1 := by linarith [(Nat.cast_nonneg n : (0:ℝ)≤(n:ℝ))]
  have hp : 0<1/((n:ℝ)+1) := by positivity
  have hu : 1/((n:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr hn
  dsimp [entropyTimeRadius]
  constructor
  · positivity
  · nlinarith

theorem entropy_time_exhaustion_cover (l r : ℝ) (hlr : l<r) :
    ∀ s∈Ioo l r, ∀ t∈Ioo l r, s≤t →
      ∃ n, entropyTimeLeft l r n<s ∧ t<entropyTimeRight l r n := by
  intro s hs t ht hst
  have hc : Tendsto (entropyTimeRadius l r) atTop (𝓝 0) := by
    unfold entropyTimeRadius
    have hh := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [one_div,mul_zero] using hh.const_mul ((r-l)/4)
  have h1 := hc.eventually (gt_mem_nhds (sub_pos.mpr hs.1))
  have h2 := hc.eventually (gt_mem_nhds (sub_pos.mpr ht.2))
  obtain ⟨n,hn⟩ := (h1.and h2).exists
  exact ⟨n,by dsimp [entropyTimeLeft,entropyTimeRight]; constructor <;> linarith [hn.1,hn.2]⟩

/-- A single right-continuous locally BV entropy on the ENTIRE open time
domain. All compact-integrability premises are local, as in the book. -/
theorem distribution_entropy_global_BV
    (E D : ℝ → ℝ) (l r : ℝ) (hlr : l<r)
    (hE : ∀ u v, l<u → u≤v → v<r → IntegrableOn E (Icc u v) volume)
    (hD : ∀ u v, l<u → u≤v → v<r → IntervalIntegrable D volume u v)
    (hweak : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
      (∀ t, 0≤φ t) → -(∫ t, E t*deriv (φ : ℝ → ℝ) t) ≤ ∫ t, D t*φ t) :
    ∃ H : ℝ → ℝ, E =ᵐ[volume.restrict (Ioo l r)] H ∧
      LocallyBoundedVariationOn H (Ioo l r) ∧
      (∀ t∈Ioo l r, ContinuousWithinAt H (Ici t) t) ∧
      (∀ s∈Ioo l r, ∀ t∈Ioo l r, s≤t → H t-H s ≤ ∫ x in s..t, D x) := by
  let a := entropyTimeLeft l r
  let b := entropyTimeRight l r
  have hh : ∀ n, ∃ F : ℝ → ℝ,
      E =ᵐ[volume.restrict (Icc (a n) (b n))] F ∧
      BoundedVariationOn F (Icc (a n) (b n)) ∧
      (∀ t∈Icc (a n) (b n), ContinuousWithinAt F (Ici t) t) ∧
      (∀ s∈Icc (a n) (b n), ∀ t∈Icc (a n) (b n), s≤t →
        F t-F s ≤ ∫ x in s..t, D x) := by
    intro n
    let e := entropyTimeRadius l r n
    have he := entropyTimeRadius_bounds l r hlr n
    have he0 : 0<e := he.1
    have he1 : e≤(r-l)/4 := he.2
    let u := l+e/2
    let v := r-e/2
    have hu : l<u := by dsimp [u]; linarith
    have hv : v<r := by dsimp [v]; linarith
    have huv : u≤v := by dsimp [u,v]; linarith
    apply distribution_entropy_exists_BV_representative E D u v (a n) (b n)
      (by dsimp [u,a,entropyTimeLeft]; change l+e/2<l+e; linarith)
      (by change l+e≤r-e; linarith)
      (by change r-e<r-e/2; linarith)
      (hD u v hu huv hv) (hE u v hu huv hv)
    intro φ hs hp
    exact hweak φ (hs.trans (by intro t ht; exact ⟨hu.trans ht.1,ht.2.trans hv⟩)) hp
  choose F hF using hh
  apply glue_entropy_BV_atlas E D l r a b F (entropy_time_exhaustion_cover l r hlr)
  · exact fun n => (hF n).1
  · exact fun n => (hF n).2.1
  · exact fun n => (hF n).2.2.1
  · exact fun n => (hF n).2.2.2
end
end LSV
