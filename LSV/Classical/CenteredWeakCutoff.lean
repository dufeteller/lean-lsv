import LSV.Classical.WeakDerivativeTranslation

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def rectangleCenteredExtension (Lx Ly : ℝ) (p : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  (Icc 0 Lx ×ˢ Icc 0 Ly).indicator p (z+(Lx/2,Ly/2))

/-- Local weak derivatives on the centred cell. The multiplier is interior,
so the zero extension creates no seam term. -/
theorem centered_rectangle_weak_cutoff_derivative (Lx Ly : ℝ) (p D : ℝ×ℝ→ℝ)
    (hp : Integrable p (rectangleMeasure Lx Ly)) (hD : Integrable D (rectangleMeasure Lx Ly))
    (v : ℝ×ℝ)
    (hw : ∀ ψ : ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→tsupport ψ⊆Ioo 0 Lx ×ˢ Ioo 0 Ly→
      (∫ z,D z*ψ z ∂rectangleMeasure Lx Ly)=
        -(∫ z,p z*fderiv ℝ ψ z v ∂rectangleMeasure Lx Ly))
    (χ : ℝ×ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : ∀ z∈tsupport χ,z+(Lx/2,Ly/2)∈Ioo 0 Lx ×ˢ Ioo 0 Ly) :
    Integrable (fun z=>χ z*rectangleCenteredExtension Lx Ly p z) volume ∧
    Integrable (fun z=>χ z*D (z+(Lx/2,Ly/2))+p (z+(Lx/2,Ly/2))*fderiv ℝ χ z v) volume ∧
    ∀ φ : smoothCompactTests,
      (∫ z,(χ z*D (z+(Lx/2,Ly/2))+p (z+(Lx/2,Ly/2))*fderiv ℝ χ z v)*φ z ∂volume)=
        -(∫ z,χ z*rectangleCenteredExtension Lx Ly p z*smoothTestDerivative v φ z ∂volume) := by
  let c : ℝ×ℝ:=(Lx/2,Ly/2)
  let X : ℝ×ℝ→ℝ:=fun z=>χ (z+ -c)
  have hX : ContDiff ℝ ∞ X:=hχ.comp (contDiff_id.add contDiff_const)
  have hcX : HasCompactSupport X:=hcχ.comp_homeomorph (Homeomorph.addRight (-c))
  have hsX : tsupport X⊆Ioo 0 Lx ×ˢ Ioo 0 Ly := by
    intro z hz
    have hh : z+ -c∈tsupport χ :=
      tsupport_comp_subset_preimage χ (continuous_id.add continuous_const) hz
    have h:=hsχ (z+ -c) hh
    change z+ -c+c∈Ioo 0 Lx ×ˢ Ioo 0 Ly at h
    simpa only [neg_add_cancel_right] using h
  have hloc:=rectangle_weak_cutoff_derivative Lx Ly p D hp hD v hw X hX hcX hsX
  have ht:=weak_global_derivative_translate (fun z=>X z*p z)
    (fun z=>X z*D z+p z*fderiv ℝ X z v) v c hloc.1 hloc.2.1 hloc.2.2
  have hq : (fun z=>X (z+c)*p (z+c))=fun z=>χ z*rectangleCenteredExtension Lx Ly p z := by
    funext z
    dsimp only [X,rectangleCenteredExtension]
    rw [add_neg_cancel_right]
    change χ z*p (z+c)=χ z*(Icc 0 Lx ×ˢ Icc 0 Ly).indicator p (z+c)
    by_cases hz : z+c∈Icc 0 Lx ×ˢ Icc 0 Ly
    · rw [indicator_of_mem hz]
    · have hχzero : χ z=0 := by
        by_contra hn
        have hh:=hsχ z (subset_closure hn)
        exact hz ⟨⟨hh.1.1.le,hh.1.2.le⟩,⟨hh.2.1.le,hh.2.2.le⟩⟩
      simp only [hχzero,zero_mul]
  have hgrad : (fun z=>X (z+c)*D (z+c)+p (z+c)*fderiv ℝ X (z+c) v)=
      fun z=>χ z*D (z+c)+p (z+c)*fderiv ℝ χ z v := by
    funext z
    have hd:=smooth_directional_derivative_translate χ hχ (-c) (z+c) v
    change fderiv ℝ X (z+c) v=fderiv ℝ χ (z+c+ -c) v at hd
    simp only [add_neg_cancel_right] at hd
    dsimp only [X]
    rw [add_neg_cancel_right]
    change χ z*D (z+c)+p (z+c)*fderiv ℝ X (z+c) v=_
    rw [hd]
  change Integrable (fun z=>X (z+c)*p (z+c)) volume ∧
    Integrable (fun z=>X (z+c)*D (z+c)+p (z+c)*fderiv ℝ X (z+c) v) volume ∧
    (∀ φ : smoothCompactTests,
      (∫ z,(X (z+c)*D (z+c)+p (z+c)*fderiv ℝ X (z+c) v)*φ z ∂volume)=
        -(∫ z,X (z+c)*p (z+c)*smoothTestDerivative v φ z ∂volume)) at ht
  refine ⟨hq ▸ ht.1,hgrad ▸ ht.2.1,?_⟩
  intro φ
  have he:=ht.2.2 φ
  simp_rw [show ∀ z,X (z+c)*D (z+c)+p (z+c)*fderiv ℝ X (z+c) v=
    χ z*D (z+c)+p (z+c)*fderiv ℝ χ z v from fun z=>congrFun hgrad z,
    show ∀ z,X (z+c)*p (z+c)=χ z*rectangleCenteredExtension Lx Ly p z from fun z=>congrFun hq z] at he
  exact he

end
end LSV
