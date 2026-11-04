import LSV.SpatialCompactLocalization

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The near-field source cutoff leaves space between the killed ball
of radius 2(n+1) and the coefficient-localization plateau of radius 4(n+1). -/
def adjointBufferBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn:=3*((n:ℝ)+1)
  rOut:=4*((n:ℝ)+1)
  rIn_pos:=by positivity
  rIn_lt_rOut:=by have hn:=Nat.cast_nonneg (α:=ℝ) n; linarith

def spatialAdjointBufferCutoff (n : ℕ) (z : ℝ×ℝ) : ℝ :=
  adjointBufferBump n z.1*adjointBufferBump n z.2

theorem spatialAdjointBufferCutoff_smooth (n : ℕ) :
    ContDiff ℝ ∞ (spatialAdjointBufferCutoff n) :=
  ((adjointBufferBump n).contDiff.comp contDiff_fst).mul
    ((adjointBufferBump n).contDiff.comp contDiff_snd)

theorem spatialAdjointBufferCutoff_bounds (n : ℕ) (z : ℝ×ℝ) :
    0≤spatialAdjointBufferCutoff n z ∧ spatialAdjointBufferCutoff n z≤1 :=
  ⟨mul_nonneg (adjointBufferBump n).nonneg (adjointBufferBump n).nonneg,
    (mul_le_mul (adjointBufferBump n).le_one (adjointBufferBump n).le_one
      (adjointBufferBump n).nonneg (by norm_num)).trans (by norm_num)⟩

theorem spatialAdjointBufferCutoff_one (n : ℕ) (z : ℝ×ℝ)
    (hz : ‖z‖≤3*((n:ℝ)+1)) : spatialAdjointBufferCutoff n z=1 := by
  have hx : adjointBufferBump n z.1=1 := (adjointBufferBump n).one_of_mem_closedBall (by
    simpa [adjointBufferBump,Real.dist_eq,Real.norm_eq_abs] using (norm_fst_le z).trans hz)
  have hy : adjointBufferBump n z.2=1 := (adjointBufferBump n).one_of_mem_closedBall (by
    simpa [adjointBufferBump,Real.dist_eq,Real.norm_eq_abs] using (norm_snd_le z).trans hz)
  simp only [spatialAdjointBufferCutoff,hx,hy,one_mul]

theorem spatialAdjointBufferCutoff_tsupport (n : ℕ) :
    tsupport (spatialAdjointBufferCutoff n)⊆Metric.closedBall 0 (4*((n:ℝ)+1)) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  have hx : adjointBufferBump n z.1≠0 := by
    intro h
    exact hz (by simp [spatialAdjointBufferCutoff,h])
  have hy : adjointBufferBump n z.2≠0 := by
    intro h
    exact hz (by simp [spatialAdjointBufferCutoff,h])
  have hx' : |z.1|<4*((n:ℝ)+1) := by
    have hh : z.1∈Function.support (adjointBufferBump n):=hx
    rw [(adjointBufferBump n).support_eq] at hh
    simpa [adjointBufferBump,Metric.mem_ball,Real.dist_eq] using hh
  have hy' : |z.2|<4*((n:ℝ)+1) := by
    have hh : z.2∈Function.support (adjointBufferBump n):=hy
    rw [(adjointBufferBump n).support_eq] at hh
    simpa [adjointBufferBump,Metric.mem_ball,Real.dist_eq] using hh
  have hn : ‖z‖≤4*((n:ℝ)+1) := by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using And.intro hx'.le hy'.le
  simpa only [Metric.mem_closedBall,dist_zero_right] using hn

theorem spatialAdjointBufferCutoff_compact (n : ℕ) :
    HasCompactSupport (spatialAdjointBufferCutoff n) :=
  (isCompact_closedBall (0 : ℝ×ℝ) (4*((n:ℝ)+1))).of_isClosed_subset
    (isClosed_tsupport _) (spatialAdjointBufferCutoff_tsupport n)

end
end LSV
