import LSV.PlanarPathExit
import LSV.ScalarPolygonalCell
import Mathlib.Analysis.Normed.Module.Convex

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- On a cell the actual planar interpolation is the convex combination
of its two actual vertices. -/
theorem planarPolygonalPath_cell (T : ℝ) (N k : ℕ) (hk : k<N)
    (h : ℝ) (hh : 0<h) (s : Icc (0:ℝ) T)
    (hs : (k:ℝ)*h≤s.1) (hs' : s.1≤((k:ℝ)+1)*h) (z : ℕ→ℝ×ℝ) :
    planarPolygonalPath T N h z s =
      (1-(s.1/h-(k:ℝ))) • z k + (s.1/h-(k:ℝ)) • z (k+1) := by
  apply Prod.ext
  · change scalarPolygonal N h (fun j=>(z j).1) s.1 =
      (1-(s.1/h-(k:ℝ)))*(z k).1+(s.1/h-(k:ℝ))*(z (k+1)).1
    have he := scalarPolygonal_cell N k hk h hh s.1 hs hs' (fun j=>(z j).1)
    linarith
  · change scalarPolygonal N h (fun j=>(z j).2) s.1 =
      (1-(s.1/h-(k:ℝ)))*(z k).2+(s.1/h-(k:ℝ))*(z (k+1)).2
    have he := scalarPolygonal_cell N k hk h hh s.1 hs hs' (fun j=>(z j).2)
    linarith

/-- Survival of the continuous polygonal path up to an actual grid time
is exactly survival of every vertex up to that grid index. The converse
uses convexity of the open ball, not an assumed path/grid equivalence. -/
theorem planarPolygonalPath_alive_grid (T : ℝ) (N n : ℕ) (hn : n≤N)
    (h : ℝ) (hh : 0<h) (z : ℕ→ℝ×ℝ)
    (ht : (n:ℝ)*h∈Icc (0:ℝ) T) (R : ℝ) :
    PlanarPathAlive R ⟨(n:ℝ)*h,ht⟩ (planarPolygonalPath T N h z) ↔
      ∀k≤n,‖z k‖<R := by
  have hT : 0≤T := ht.1.trans ht.2
  rw [planarPathAlive_iff hT]
  constructor
  · intro ha k hk
    have hkh : (k:ℝ)*h≤(n:ℝ)*h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le
    have hkt : (k:ℝ)*h∈Icc (0:ℝ) T := ⟨by positivity,hkh.trans ht.2⟩
    have hx := ha ⟨(k:ℝ)*h,hkt⟩ hkh
    simpa only [planarPolygonalPath_grid T N k (hk.trans hn) h hh.ne' z hkt] using hx
  · intro ha u hu
    by_cases he : u.1=(n:ℝ)*h
    · have heu : u=⟨(n:ℝ)*h,ht⟩ := Subtype.ext he
      rw [heu,planarPolygonalPath_grid T N n hn h hh.ne' z ht]
      exact ha n le_rfl
    · have hut : u.1<(n:ℝ)*h := lt_of_le_of_ne hu he
      let k : ℕ := ⌊u.1/h⌋₊
      have hn0 : 0≤u.1/h := div_nonneg u.2.1 hh.le
      have hkn : k<n := (Nat.floor_lt hn0).mpr ((div_lt_iff₀ hh).mpr hut)
      have hkl : (k:ℝ)≤u.1/h := Nat.floor_le hn0
      have hku : u.1/h<(k:ℝ)+1 := Nat.lt_floor_add_one _
      have hcell := planarPolygonalPath_cell T N k (hkn.trans_le hn) h hh u
        ((le_div_iff₀ hh).mp hkl) ((div_le_iff₀ hh).mp hku.le) z
      rw [hcell]
      have ha0 : z k∈Metric.ball (0:ℝ×ℝ) R := by
        simpa only [Metric.mem_ball,dist_zero_right] using ha k hkn.le
      have ha1 : z (k+1)∈Metric.ball (0:ℝ×ℝ) R := by
        simpa only [Metric.mem_ball,dist_zero_right] using ha (k+1) hkn
      have hc := (convex_ball (0:ℝ×ℝ) R) ha0 ha1
        (show 0≤1-(u.1/h-(k:ℝ)) by linarith)
        (show 0≤u.1/h-(k:ℝ) by linarith) (by ring :
          1-(u.1/h-(k:ℝ))+(u.1/h-(k:ℝ))=1)
      simpa only [Metric.mem_ball,dist_zero_right] using hc

end
end LSV
