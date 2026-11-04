import LSV.ScalarTightnessCutoff
import LSV.SmoothTestLinearity
import LSV.CompactSpatialPeriodization

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace LSV
noncomputable section

theorem partialX_smooth_mul (f g : ℝ×ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialX (fun z=>f z*g z)=fun z=>partialX f z*g z+f z*partialX g z := by
  funext z
  exact (smooth_slice_derivative_x _ (hf.mul hg) z.1 z.2).unique
    ((smooth_slice_derivative_x f hf z.1 z.2).mul (smooth_slice_derivative_x g hg z.1 z.2))

theorem partialY_smooth_mul (f g : ℝ×ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialY (fun z=>f z*g z)=fun z=>partialY f z*g z+f z*partialY g z := by
  funext z
  exact (smooth_slice_derivative_y _ (hf.mul hg) z.1 z.2).unique
    ((smooth_slice_derivative_y f hf z.1 z.2).mul (smooth_slice_derivative_y g hg z.1 z.2))

theorem partialXX_smooth_mul (f g : ℝ×ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialX (partialX (fun z=>f z*g z))=fun z=>
      partialX (partialX f) z*g z+2*partialX f z*partialX g z+f z*partialX (partialX g) z := by
  rw [partialX_smooth_mul f g hf hg,
    partialX_test_add _ _ ((smooth_partialX _ hf).mul hg) (hf.mul (smooth_partialX _ hg)),
    partialX_smooth_mul _ _ (smooth_partialX _ hf) hg,
    partialX_smooth_mul _ _ hf (smooth_partialX _ hg)]
  funext z
  dsimp only
  ring

theorem partialYX_smooth_mul (f g : ℝ×ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialY (partialX (fun z=>f z*g z))=fun z=>
      partialY (partialX f) z*g z+partialX f z*partialY g z+
        partialY f z*partialX g z+f z*partialY (partialX g) z := by
  rw [partialX_smooth_mul f g hf hg,
    partialY_test_add _ _ ((smooth_partialX _ hf).mul hg) (hf.mul (smooth_partialX _ hg)),
    partialY_smooth_mul _ _ (smooth_partialX _ hf) hg,
    partialY_smooth_mul _ _ hf (smooth_partialX _ hg)]
  funext z
  dsimp only
  ring

theorem partialYY_smooth_mul (f g : ℝ×ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialY (partialY (fun z=>f z*g z))=fun z=>
      partialY (partialY f) z*g z+2*partialY f z*partialY g z+f z*partialY (partialY g) z := by
  rw [partialY_smooth_mul f g hf hg,
    partialY_test_add _ _ ((smooth_partialY _ hf).mul hg) (hf.mul (smooth_partialY _ hg)),
    partialY_smooth_mul _ _ (smooth_partialY _ hf) hg,
    partialY_smooth_mul _ _ hf (smooth_partialY _ hg)]
  funext z
  dsimp only
  ring

theorem spatialTestJet_mul_bound (f g : ℝ×ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hbF : ∀ i z,|spatialTestJet f i z|≤A) (hbG : ∀ i z,|spatialTestJet g i z|≤B) :
    ∀ i z,|spatialTestJet (fun z=>f z*g z) i z|≤4*A*B := by
  have hb (i j : Fin 6) (z : ℝ×ℝ) :
      |spatialTestJet f i z*spatialTestJet g j z|≤A*B:=by
    rw [abs_mul]
    exact mul_le_mul (hbF i z) (hbG j z) (abs_nonneg _) hA
  have hAB : 0≤A*B:=mul_nonneg hA hB
  have hsmall : A*B≤4*A*B:=by nlinarith only [hAB]
  have htwo : A*B+A*B≤4*A*B:=by nlinarith only [hAB]
  intro i z
  have h1:=hb 1 0 z; have h2:=hb 0 1 z
  have hy1:=hb 2 0 z; have hy2:=hb 0 2 z
  have hxx1:=hb 3 0 z; have hxx2:=hb 1 1 z; have hxx3:=hb 0 3 z
  have hxy1:=hb 4 0 z; have hxy2:=hb 1 2 z; have hxy3:=hb 2 1 z; have hxy4:=hb 0 4 z
  have hyy1:=hb 5 0 z; have hyy2:=hb 2 2 z; have hyy3:=hb 0 5 z
  simp only [spatialTestJet,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ] at h1 h2 hy1 hy2 hxx1 hxx2 hxx3 hxy1 hxy2 hxy3 hxy4 hyy1 hyy2 hyy3
  have hxx2' : |2*partialX f z*partialX g z|≤2*(A*B):=by
    rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left hxx2 (by norm_num)
  have hyy2' : |2*partialY f z*partialY g z|≤2*(A*B):=by
    rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left hyy2 (by norm_num)
  fin_cases i
  · exact (hb 0 0 z).trans hsmall
  · change |partialX (fun z=>f z*g z) z|≤_
    rw [partialX_smooth_mul f g hf hg]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans htwo)
  · change |partialY (fun z=>f z*g z) z|≤_
    rw [partialY_smooth_mul f g hf hg]
    exact (abs_add_le _ _).trans ((add_le_add hy1 hy2).trans htwo)
  · change |partialX (partialX (fun z=>f z*g z)) z|≤_
    rw [partialXX_smooth_mul f g hf hg]
    calc
      _≤(|partialX (partialX f) z*g z|+|2*partialX f z*partialX g z|)+|f z*partialX (partialX g) z|:=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _≤(A*B+2*(A*B))+A*B:=add_le_add (add_le_add hxx1 hxx2') hxx3
      _=4*A*B:=by ring
  · change |partialY (partialX (fun z=>f z*g z)) z|≤_
    rw [partialYX_smooth_mul f g hf hg]
    calc
      _≤((|partialY (partialX f) z*g z|+|partialX f z*partialY g z|)+
          |partialY f z*partialX g z|)+|f z*partialY (partialX g) z|:=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _≤((A*B+A*B)+A*B)+A*B:=add_le_add (add_le_add (add_le_add hxy1 hxy2) hxy3) hxy4
      _=4*A*B:=by ring
  · change |partialY (partialY (fun z=>f z*g z)) z|≤_
    rw [partialYY_smooth_mul f g hf hg]
    calc
      _≤(|partialY (partialY f) z*g z|+|2*partialY f z*partialY g z|)+|f z*partialY (partialY g) z|:=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _≤(A*B+2*(A*B))+A*B:=add_le_add (add_le_add hyy1 hyy2') hyy3
      _=4*A*B:=by ring

/-- Concrete compact cutoffs. Their radii increase independently of the law. -/
def spatialSmoothCutoff (m : ℕ) (z : ℝ×ℝ) : ℝ :=
  coefficientFactorCutoff m z.1*coefficientFactorCutoff m z.2

theorem spatialSmoothCutoff_smooth (m : ℕ) : ContDiff ℝ ∞ (spatialSmoothCutoff m) :=
  ((coefficientFactorCutoff m).contDiff.comp contDiff_fst).mul
    ((coefficientFactorCutoff m).contDiff.comp contDiff_snd)

theorem spatialSmoothCutoff_bounds (m : ℕ) (z : ℝ×ℝ) :
    0≤spatialSmoothCutoff m z ∧ spatialSmoothCutoff m z≤1 :=
  ⟨mul_nonneg (coefficientFactorCutoff m).nonneg (coefficientFactorCutoff m).nonneg,
    (mul_le_mul (coefficientFactorCutoff m).le_one (coefficientFactorCutoff m).le_one
      (coefficientFactorCutoff m).nonneg (by norm_num)).trans (by norm_num)⟩

theorem spatialSmoothCutoff_compact (m : ℕ) : HasCompactSupport (spatialSmoothCutoff m) := by
  apply HasCompactSupport.intro' ((coefficientFactorCutoff m).hasCompactSupport.prod
    (coefficientFactorCutoff m).hasCompactSupport) ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro z hz
  have hz' : z.1∉tsupport (coefficientFactorCutoff m) ∨ z.2∉tsupport (coefficientFactorCutoff m):=by
    simpa only [mem_prod,not_and_or] using hz
  rcases hz' with hz'|hz'
  · simp [spatialSmoothCutoff,image_eq_zero_of_notMem_tsupport hz']
  · simp [spatialSmoothCutoff,image_eq_zero_of_notMem_tsupport hz']

/-- The cutoff equals one on a full neighbourhood of each fixed point once
its radius is sufficiently large. All derivatives are therefore eventually exact. -/
theorem spatialSmoothCutoff_eventually_one (z : ℝ×ℝ) :
    ∀ᶠ m : ℕ in atTop,spatialSmoothCutoff m=ᶠ[𝓝 z](fun _=>1) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (max |z.1| |z.2|))] with m hm
  have hx : |z.1|<(m:ℝ)+1:=by have:=le_max_left |z.1| |z.2|; linarith
  have hy : |z.2|<(m:ℝ)+1:=by have:=le_max_right |z.1| |z.2|; linarith
  have ho : IsOpen {w : ℝ×ℝ | |w.1|<(m:ℝ)+1 ∧ |w.2|<(m:ℝ)+1}:=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  filter_upwards [ho.mem_nhds ⟨hx,hy⟩] with w hw
  have hf (x : ℝ) (hx : |x|<(m:ℝ)+1) : coefficientFactorCutoff m x=1:=by
    apply (coefficientFactorCutoff m).one_of_mem_closedBall
    simpa [coefficientFactorCutoff,Real.dist_eq] using hx.le
  simp [spatialSmoothCutoff,hf _ hw.1,hf _ hw.2]

def spatialCutoffTest (m : ℕ) (φ : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=spatialSmoothCutoff m z*φ z

theorem spatialCutoffTest_smooth (m : ℕ) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (spatialCutoffTest m φ):=(spatialSmoothCutoff_smooth m).mul hφ

theorem spatialCutoffTest_compact (m : ℕ) (φ : ℝ×ℝ→ℝ) :
    HasCompactSupport (spatialCutoffTest m φ):=(spatialSmoothCutoff_compact m).mul_right

theorem spatialCutoffTest_jet_eventuallyEq (φ : ℝ×ℝ→ℝ) (i : Fin 6) (z : ℝ×ℝ) :
    ∀ᶠ m : ℕ in atTop,spatialTestJet (spatialCutoffTest m φ) i z=spatialTestJet φ i z:=by
  filter_upwards [spatialSmoothCutoff_eventually_one z] with m hm
  have he : spatialCutoffTest m φ=ᶠ[𝓝 z]φ:=by
    filter_upwards [hm] with w hw
    simp [spatialCutoffTest,hw]
  fin_cases i
  · exact he.eq_of_nhds
  · exact (partialX_eventuallyEq he).eq_of_nhds
  · exact (partialY_eventuallyEq he).eq_of_nhds
  · exact (partialX_eventuallyEq (partialX_eventuallyEq he)).eq_of_nhds
  · exact (partialY_eventuallyEq (partialX_eventuallyEq he)).eq_of_nhds
  · exact (partialY_eventuallyEq (partialY_eventuallyEq he)).eq_of_nhds

end
end LSV
