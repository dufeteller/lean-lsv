import LSV.ScalarLawCompactnessTools
import LSV.AsymptoticArzelaAscoli

open Set Filter Topology
open scoped Uniformity
set_option autoImplicit false
namespace LSV
noncomputable section

/-- On a compact metric target, finitely many continuous separating tests
control each requested accuracy. Their individual eventual moduli therefore
produce an actual asymptotic modulus in the target metric. -/
theorem compact_asymptotic_modulus_of_separating_tests
    {A X J : Type*} [MetricSpace A] [CompactSpace A] [MetricSpace X]
    (φ : A→J→ℝ) (hc : Continuous φ) (hi : Function.Injective φ)
    (F : ℕ→X→A)
    (htest : ∀ j,∃ C : ℝ,0≤C ∧ ∃ N : ℕ,∀ n,N≤n→∀ x y,
      |φ (F n x) j-φ (F n y) j|≤C*dist x y) :
    ∀ ε : ℝ,0<ε→∃ δ : ℝ,0<δ ∧ ∃ N : ℕ,
      ∀ n,N≤n→∀ x y,dist x y<δ→dist (F n x) (F n y)≤ε := by
  classical
  intro ε hε
  have hu:=compact_isUniformInducing_of_isEmbedding (hc.isClosedEmbedding hi).isEmbedding
  have hE : {p : A×A | dist p.1 p.2<ε}∈𝓤 A:=
    Metric.uniformity_basis_dist.mem_of_mem hε
  rw [←hu.comap_uniformity] at hE
  obtain ⟨V,hV,hsub⟩:=Filter.mem_comap.mp hE
  rw [Pi.uniformity] at hV
  obtain ⟨I,hIf,U,hU,hVI⟩:=Filter.mem_iInf.mp hV
  letI : Fintype I:=hIf.fintype
  have hcoord (j : I) : ∃ δ : ℝ,0<δ ∧ ∃ N : ℕ,
      ∀ n,N≤n→∀ x y,dist x y<δ→(φ (F n x),φ (F n y))∈U j := by
    obtain ⟨W,hW,hWsub⟩:=Filter.mem_comap.mp (hU j)
    obtain ⟨η,hη,hηW⟩:=Metric.mem_uniformity_dist.mp hW
    obtain ⟨C,hC,N,hb⟩:=htest j
    refine ⟨η/(C+1),div_pos hη (by linarith),N,?_⟩
    intro n hn x y hxy
    apply hWsub
    apply hηW
    have hh:=(lt_div_iff₀ (show 0<C+1 by linarith)).mp hxy
    have hb':=hb n hn x y
    change |φ (F n x) j-φ (F n y) j|<η
    nlinarith [dist_nonneg (x:=x) (y:=y)]
  choose δ hδ N hN using hcoord
  cases isEmpty_or_nonempty I with
  | inl hI =>
    refine ⟨1,by norm_num,0,?_⟩
    intro n hn x y hxy
    apply le_of_lt
    apply hsub (a:=(F n x,F n y))
    change (φ (F n x),φ (F n y))∈V
    rw [hVI]
    exact mem_iInter.mpr (fun j=>isEmptyElim j)
  | inr hI =>
    let d:=Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty) δ
    have hd : 0<d:=(Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j _=>hδ j)
    refine ⟨d,hd,Finset.univ.sup N,?_⟩
    intro n hn x y hxy
    apply le_of_lt
    apply hsub (a:=(F n x,F n y))
    change (φ (F n x),φ (F n y))∈V
    rw [hVI]
    apply mem_iInter.mpr
    intro j
    apply hN j n ((Finset.le_sup (f:=N) (Finset.mem_univ j)).trans hn) x y
    exact hxy.trans_le (Finset.inf'_le δ (Finset.mem_univ j))

end
end LSV
