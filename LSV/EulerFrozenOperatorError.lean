import LSV.PlanarEulerGridTimes
import LSV.ScalarPathGeneratorAction
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The error incurred by freezing the state in an integrable operator
on every time cell. In the adjoint application E carries spatial jets and
F is L1; the operator may be merely measurable in time. -/
def eulerFrozenOperatorError (T : ℝ) (A : ℝ→E→L[ℝ]F) (u : ℝ→E) (n : ℕ) : ℝ :=
  ∑k∈Finset.range (n+1),‖∫s in Ioc ((k:ℝ)*planarEulerMesh T n)
    (((k:ℝ)+1)*planarEulerMesh T n),A s (u s-u ((k:ℝ)*planarEulerMesh T n))‖

theorem eulerCell_subset_time (T : ℝ) (hT : 0<T) (n k : ℕ) (hk : k≤n) :
    Icc ((k:ℝ)*planarEulerMesh T n) (((k:ℝ)+1)*planarEulerMesh T n)⊆Icc 0 T := by
  intro s hs
  have hh:0<planarEulerMesh T n:=planarEulerMesh_pos T hT n
  refine ⟨(mul_nonneg (Nat.cast_nonneg k) hh.le).trans hs.1,hs.2.trans ?_⟩
  calc
    _≤((n:ℝ)+1)*planarEulerMesh T n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hk 1) hh.le
    _=T := by simpa only [Nat.cast_add,Nat.cast_one] using planarEulerMesh_covers T n

/-- These are genuine Bochner integrals: measurability and integrability
follow from the integrable operator and the continuous state curve. -/
theorem eulerFrozenOperator_cell_integrable (T : ℝ) (hT : 0<T)
    (A : ℝ→E→L[ℝ]F) (hA : IntegrableOn A (Icc 0 T))
    (u : ℝ→E) (hu : Continuous u) (n k : ℕ) (hk : k≤n) :
    IntegrableOn (fun s=>A s (u s-u ((k:ℝ)*planarEulerMesh T n)))
      (Ioc ((k:ℝ)*planarEulerMesh T n) (((k:ℝ)+1)*planarEulerMesh T n)) := by
  let a := (k:ℝ)*planarEulerMesh T n
  let b := ((k:ℝ)+1)*planarEulerMesh T n
  have hi : IntegrableOn A (Ioc a b) := hA.mono_set
    (Ioc_subset_Icc_self.trans (eulerCell_subset_time T hT n k hk))
  obtain ⟨B,hB⟩:=isCompact_Icc.bddAbove_image (hu.sub continuous_const).norm.continuousOn
  have hm : AEStronglyMeasurable (fun s=>A s (u s-u a)) (volume.restrict (Ioc a b)) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hi.aestronglyMeasurable.prodMk (hu.sub continuous_const).aestronglyMeasurable)
  apply (hi.norm.mul_const B).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (A s).le_opNorm (u s-u a) |>.trans
    (mul_le_mul_of_nonneg_left (hB (mem_image_of_mem _ ⟨hs.1.le,hs.2⟩)) (norm_nonneg _))

/-- An explicit small-oscillation estimate. Only the L1 time budget of
the operator enters; no pointwise time regularity or uniform time bound
on A is needed. -/
theorem eulerFrozenOperatorError_bound (T : ℝ) (hT : 0<T)
    (A : ℝ→E→L[ℝ]F) (hA : IntegrableOn A (Icc 0 T))
    (u : ℝ→E) (n : ℕ) (η : ℝ)
    (hosc : ∀k : ℕ,k≤n→∀s∈Icc ((k:ℝ)*planarEulerMesh T n)
      (((k:ℝ)+1)*planarEulerMesh T n),‖u s-u ((k:ℝ)*planarEulerMesh T n)‖≤η) :
    eulerFrozenOperatorError T A u n≤η*(∫s in Ioc 0 T,‖A s‖) := by
  have hcell (k : ℕ) : (k:ℝ)*planarEulerMesh T n≤((k+1:ℕ):ℝ)*planarEulerMesh T n := by
    push_cast
    nlinarith [planarEulerMesh_pos T hT n]
  have hi (k : ℕ) (hk : k<n+1) :
      IntegrableOn (fun s=>‖A s‖) (Ioc ((k:ℝ)*planarEulerMesh T n)
        (((k:ℝ)+1)*planarEulerMesh T n)) :=
    (show IntegrableOn (fun s=>‖A s‖) (Icc 0 T) volume from hA.norm).mono_set
    (Ioc_subset_Icc_self.trans (eulerCell_subset_time T hT n k (Nat.le_of_lt_succ hk)))
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun k:ℕ=>(k:ℝ)*planarEulerMesh T n) (n:=n+1)
    (f:=fun s=>‖A s‖) (fun k hk=>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hcell k)).mpr (by simpa using hi k hk))
  simp_rw [intervalIntegral.integral_of_le (hcell _)] at hs
  simp only [Nat.cast_zero,zero_mul,planarEulerMesh_covers] at hs
  rw [intervalIntegral.integral_of_le hT.le] at hs
  calc
    _≤∑k∈Finset.range (n+1),η*(∫s in Ioc ((k:ℝ)*planarEulerMesh T n)
          (((k:ℝ)+1)*planarEulerMesh T n),‖A s‖) := by
      apply Finset.sum_le_sum
      intro k hk
      have hki:=Finset.mem_range.mp hk
      have he:=norm_integral_le_of_norm_le ((hi k hki).const_mul η) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact ((A s).le_opNorm _).trans (by
          simpa only [mul_comm η] using mul_le_mul_of_nonneg_left
            (hosc k (Nat.le_of_lt_succ hki) s ⟨hs.1.le,hs.2⟩) (norm_nonneg (A s))))
      simpa only [integral_const_mul] using he
    _=η*(∫s in Ioc 0 T,‖A s‖) := by
      rw [←Finset.mul_sum]
      congr 1
      simpa only [Nat.cast_add,Nat.cast_one] using hs

/-- Summed freezing errors vanish for continuous state curves and merely
integrable time-dependent operators. This estimates a sum of norms, not
only the norm of a telescoping sum. -/
theorem eulerFrozenOperatorError_tendsto (T : ℝ) (hT : 0<T)
    (A : ℝ→E→L[ℝ]F) (hA : IntegrableOn A (Icc 0 T))
    (u : ℝ→E) (hu : Continuous u) :
    Tendsto (eulerFrozenOperatorError T A u) atTop (𝓝 0) := by
  let B : ℝ:=∫s in Ioc 0 T,‖A s‖
  have hB:0≤B:=integral_nonneg (fun s=>norm_nonneg _)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n=>ha.trans_le
      (Finset.sum_nonneg (fun k hk=>norm_nonneg _)))
  · intro b hb
    have hη:0<b/(B+1):=div_pos hb (by linarith)
    obtain ⟨δ,hδ,hd⟩:=Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hu.continuousOn) (b/(B+1)) hη
    filter_upwards [(planarEulerMesh_tendsto_zero T).eventually (gt_mem_nhds hδ)] with n hn
    have hosc : ∀k : ℕ,k≤n→∀s∈Icc ((k:ℝ)*planarEulerMesh T n)
        (((k:ℝ)+1)*planarEulerMesh T n),‖u s-u ((k:ℝ)*planarEulerMesh T n)‖≤b/(B+1) := by
      intro k hk s hs
      have hle:(k:ℝ)*planarEulerMesh T n≤((k:ℝ)+1)*planarEulerMesh T n := by
        nlinarith [planarEulerMesh_pos T hT n]
      have hh:=hd s (eulerCell_subset_time T hT n k hk hs)
        ((k:ℝ)*planarEulerMesh T n) (eulerCell_subset_time T hT n k hk ⟨le_rfl,hle⟩)
        (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
            have he:s-(k:ℝ)*planarEulerMesh T n≤planarEulerMesh T n:=by nlinarith [hs.2]
            exact he.trans_lt hn)
      simpa only [dist_eq_norm] using hh.le
    apply (eulerFrozenOperatorError_bound T hT A hA u n (b/(B+1)) hosc).trans_lt
    change b/(B+1)*B<b
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0<B+1)]
    nlinarith

/-- A state curve only defined on the original compact time interval is
sufficient. The clamp is a harmless continuous extension, not a new
regularity assumption beyond the endpoints of the book's time horizon. -/
theorem eulerFrozenOperatorError_timeCurve_tendsto (T : ℝ) (hT : 0<T)
    (A : ℝ→E→L[ℝ]F) (hA : IntegrableOn A (Icc 0 T))
    (u : Icc (0:ℝ) T→E) (hu : Continuous u) :
    Tendsto (eulerFrozenOperatorError T A (fun s=>u (scalarTimeClamp T hT.le s)))
      atTop (𝓝 0) :=
  eulerFrozenOperatorError_tendsto T hT A hA _ (hu.comp (scalarTimeClamp T hT.le).continuous)

end
end LSV
