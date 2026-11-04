import LSV.PlanarEllipticCholesky
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Order.Compact

open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace LSV
noncomputable section

/-- On a bounded set of uniformly elliptic covariance entries, the
Cholesky map and its true derivative have a common bound. -/
theorem planarCholesky_uniform_C1_bound (ε M : ℝ) (hε : 0<ε) :
    ∃B : ℝ,0≤B ∧ ∀A C E : ℝ,
      |A|≤M→|C|≤M→|E|≤M→
      (∀u v : ℝ,ε*(u^2+v^2)≤A*u^2+2*C*u*v+E*v^2)→
      ∀i : Fin 3,
        ‖planarCholesky A C E i‖≤B ∧
        ‖fderiv ℝ (fun z : ℝ×(ℝ×ℝ)=>planarCholesky z.1 z.2.1 z.2.2 i) (A,(C,E))‖≤B := by
  let S : Set (ℝ×(ℝ×ℝ)):=Icc (-M,(-M,-M)) (M,(M,M)) ∩
    {z | ε≤z.1 ∧ ε*z.1≤z.1*z.2.2-z.2.1^2}
  have hclosed : IsClosed {z : ℝ×(ℝ×ℝ) | ε≤z.1 ∧ ε*z.1≤z.1*z.2.2-z.2.1^2}:=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le (show Continuous (fun z : ℝ×(ℝ×ℝ)=>ε*z.1) by fun_prop)
        (show Continuous (fun z : ℝ×(ℝ×ℝ)=>z.1*z.2.2-z.2.1^2) by fun_prop))
  have hS : IsCompact S:=isCompact_Icc.inter_right hclosed
  have hpos (z : ℝ×(ℝ×ℝ)) (hz : z∈S) : 0<z.1 ∧ 0<z.2.2-z.2.1^2/z.1 := by
    have ha:=hε.trans_le hz.2.1
    refine ⟨ha,lt_of_lt_of_le hε ?_⟩
    rw [le_sub_iff_add_le,←mul_le_mul_iff_left₀ ha]
    field_simp
    nlinarith [hz.2.2]
  let F : Fin 3→(ℝ×(ℝ×ℝ))→ℝ:=fun i z=>planarCholesky z.1 z.2.1 z.2.2 i
  have hcd (i : Fin 3) (z) (hz : z∈S) : ContDiffAt ℝ 1 (F i) z:=
    planarCholesky_contDiffAt _ _ _ z (by fun_prop) (by fun_prop) (by fun_prop)
      (hpos z hz).1 (hpos z hz).2 i
  have hb (i : Fin 3) : ∃B : ℝ,∀z∈S,‖F i z‖+‖fderiv ℝ (F i) z‖≤B := by
    have hc : ContinuousOn (fun z=>‖F i z‖+‖fderiv ℝ (F i) z‖) S:=by
      intro z hz
      exact (((hcd i z hz).continuousAt.norm).add
        ((hcd i z hz).continuousAt_fderiv (by norm_num)).norm).continuousWithinAt
    obtain ⟨B,hB⟩:=hS.bddAbove_image hc
    exact ⟨B,fun z hz=>hB (mem_image_of_mem _ hz)⟩
  choose B hb using hb
  refine ⟨∑i : Fin 3,|B i|,Finset.sum_nonneg (fun _ _=>abs_nonneg _),?_⟩
  intro A C E hA hC hE hell i
  have hp:=planar_elliptic_pivots A C E ε hε hell
  have hdet : ε*A≤A*E-C^2:=by
    have h:=mul_le_mul_of_nonneg_left hp.2 (hε.le.trans hp.1)
    have hAz : A≠0:=(hε.trans_le hp.1).ne'
    have heq : A*(E-C^2/A)=A*E-C^2:=by field_simp
    rw [heq] at h
    nlinarith
  have hz : (A,(C,E))∈S:=by
    refine ⟨?_,hp.1,hdet⟩
    exact ⟨⟨(abs_le.mp hA).1,(abs_le.mp hC).1,(abs_le.mp hE).1⟩,
      ⟨(abs_le.mp hA).2,(abs_le.mp hC).2,(abs_le.mp hE).2⟩⟩
  have hb':=hb i (A,(C,E)) hz
  have hsum : B i≤∑j : Fin 3,|B j|:=
    (le_abs_self _).trans (Finset.single_le_sum (f:=fun j : Fin 3=>|B j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i))
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (hb'.trans hsum),
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hb'.trans hsum)⟩

/-- A composition bound for any three C1 entry fields. The factor's
Fréchet derivative is obtained by the chain rule for its explicit formula. -/
theorem planarCholesky_composition_C1_bound (ε M : ℝ) (hε : 0<ε) (hM : 0≤M) :
    ∃B : ℝ,0≤B ∧ ∀A C E : (ℝ×ℝ)→ℝ,∀x : ℝ×ℝ,
      DifferentiableAt ℝ A x→DifferentiableAt ℝ C x→DifferentiableAt ℝ E x→
      |A x|≤M→|C x|≤M→|E x|≤M→
      ‖fderiv ℝ A x‖≤M→‖fderiv ℝ C x‖≤M→‖fderiv ℝ E x‖≤M→
      (∀u v : ℝ,ε*(u^2+v^2)≤A x*u^2+2*C x*u*v+E x*v^2)→
      ∀i : Fin 3,
        ‖planarCholesky (A x) (C x) (E x) i‖≤B ∧
        ‖fderiv ℝ (fun y=>planarCholesky (A y) (C y) (E y) i) x‖≤B := by
  obtain ⟨K,hK,hk⟩:=planarCholesky_uniform_C1_bound ε M hε
  refine ⟨K*(1+M),mul_nonneg hK (by positivity),?_⟩
  intro A C E x hAd hCd hEd hAv hCv hEv hAf hCf hEf hell i
  have hb:=hk (A x) (C x) (E x) hAv hCv hEv hell i
  have hp:=planar_elliptic_pivots (A x) (C x) (E x) ε hε hell
  let F : (ℝ×(ℝ×ℝ))→ℝ:=fun z=>planarCholesky z.1 z.2.1 z.2.2 i
  let g : (ℝ×ℝ)→ℝ×(ℝ×ℝ):=fun y=>(A y,(C y,E y))
  have hFd : DifferentiableAt ℝ F (g x):=
    (planarCholesky_contDiffAt _ _ _ (g x)
      (show ContDiffAt ℝ 1 Prod.fst (g x) by fun_prop)
      (show ContDiffAt ℝ 1 (fun z : ℝ×(ℝ×ℝ)=>z.2.1) (g x) by fun_prop)
      (show ContDiffAt ℝ 1 (fun z : ℝ×(ℝ×ℝ)=>z.2.2) (g x) by fun_prop)
      (hε.trans_le hp.1) (hε.trans_le hp.2) i).differentiableAt (by norm_num)
  have hgd:=hAd.hasFDerivAt.prodMk (hCd.hasFDerivAt.prodMk hEd.hasFDerivAt)
  have hgB : ‖fderiv ℝ g x‖≤M:=by
    rw [hgd.fderiv,ContinuousLinearMap.opNorm_prod,Prod.norm_def,
      ContinuousLinearMap.opNorm_prod,Prod.norm_def]
    exact max_le hAf (max_le hCf hEf)
  refine ⟨hb.1.trans (by nlinarith),?_⟩
  change ‖fderiv ℝ (F ∘ g) x‖≤_
  rw [fderiv_comp x hFd hgd.differentiableAt]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hb.2 hgB (norm_nonneg _) hK).trans (by nlinarith))

end
end LSV
