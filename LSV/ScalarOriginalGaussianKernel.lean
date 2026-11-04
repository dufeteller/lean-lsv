import LSV.OriginalScalarRestart
import LSV.ScalarParametrixChapmanKolmogorov
import LSV.ScalarParametrixGaussianLower

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Full transition-kernel conclusions for the actual summed parametrix.
All identities refer to this one concrete kernel. -/
def HasPositiveGaussianScalarKernel (a : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  Measurable (scalarSignedParametrix a) ∧
  (∀s t,0≤s → s<t → t≤T →
    Continuous (fun xy : ℝ × ℝ=>scalarSignedParametrix a ((s,t),xy))) ∧
  (∀s t,0≤s → s<t → t≤T → ∀x,
    Integrable (fun y=>scalarSignedParametrix a ((s,t),(x,y))) ∧
    (∫y,scalarSignedParametrix a ((s,t),(x,y)))=1 ∧
    ∀y,0<scalarSignedParametrix a ((s,t),(x,y))) ∧
  (∀s u t,0≤s → s<u → u<t → t≤T → ∀x y,
    scalarSignedParametrix a ((s,t),(x,y))=
      ∫z,scalarSignedParametrix a ((s,u),(x,z))*scalarSignedParametrix a ((u,t),(z,y))) ∧
  ∃c C B V : ℝ,0<c ∧ 0<C ∧ 0≤B ∧ 0<V ∧
    HasGaussianKernelBound (scalarSignedParametrix a) T V 1 B ∧
    ∀s t x y,0≤s → s<t → t≤T →
      c/Real.sqrt (t-s)*Real.exp (-C*|x-y|^2/(t-s))≤scalarSignedParametrix a ((s,t),(x,y))

namespace OriginalLSVCoefficientValues

/-- H1 constructs the Dirac laws at all starting times; those laws identify
the same parametrix and imply its sign and composition identity. Thus none
of positivity, Chapman--Kolmogorov, a Gaussian lower bound, or a solution
curve is assumed in this theorem. Time dependence remains merely Borel. -/
theorem scalar_representative_positive_gaussian_kernel
    (d : OriginalLSVCoefficientValues)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ|z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
    (L : ℝ≥0) (rep : ScalarLipschitzRepresentative d.a d.T d.amin d.amax L) :
    HasPositiveGaussianScalarKernel rep.coefficient d.T := by
  have hhi : 0<d.amax := d.amin_pos.trans_le d.amin_le_amax
  have hbounds : ∀u∈Icc 0 d.T,∀z,d.amin≤rep.coefficient (u,z) ∧
      rep.coefficient (u,z)≤d.amax := fun u _ z=>rep.bounds u z
  have hLip : ∀u∈Icc 0 d.T,LipschitzWith L (fun z=>rep.coefficient (u,z)) :=
    fun u _=>rep.lipschitz u
  have hiden (s t : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤d.T) (x : ℝ) :
      Integrable (fun y=>scalarSignedParametrix rep.coefficient ((s,t),(x,y))) ∧
      (∀ᵐ y,0≤scalarSignedParametrix rep.coefficient ((s,t),(x,y))) ∧
      (∫y,scalarSignedParametrix rep.coefficient ((s,t),(x,y)))=1 := by
    obtain ⟨q,hq,hq0⟩ := d.scalarRestart_exists_representative_score_density_curve
      D DD K hK hD hDD hb hsec hc L rep s x hs (hst.trans_le ht)
    have hsT : s∈Icc 0 d.T := ⟨hs,hst.le.trans ht⟩
    have hd := hq.signedParametrix
      (scalarTimeShiftCoefficient_measurable rep.coefficient rep.measurable s)
      d.amin d.amax d.amin_pos
      (scalarTimeShiftCoefficient_bounds rep.coefficient d.T s d.amin d.amax hsT hbounds)
      L (scalarTimeShiftCoefficient_lipschitz rep.coefficient d.T s L hsT hLip) x hq0
      (t-s) ⟨sub_pos.mpr hst,by linarith⟩
    simp only [scalarSignedParametrix_timeShift,add_zero,add_sub_cancel] at hd
    exact ⟨hd.1,hd.2.1,hd.2.2.1⟩
  have hnonneg (s t : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤d.T) (x y : ℝ) :
      0≤scalarSignedParametrix rep.coefficient ((s,t),(x,y)) :=
    scalarSignedParametrix_nonnegative_of_ae rep.coefficient rep.measurable d.amin d.amax d.T
      d.amin_pos hbounds L hLip s t x hs hst ht (hiden s t hs hst ht x).2.1 y
  have hcompose (s u t : ℝ) (hs : 0≤s) (hsu : s<u) (hut : u<t) (ht : t≤d.T) (x y : ℝ) :
      scalarSignedParametrix rep.coefficient ((s,t),(x,y))=
        ∫z,scalarSignedParametrix rep.coefficient ((s,u),(x,z))*
          scalarSignedParametrix rep.coefficient ((u,t),(z,y)) := by
    obtain ⟨q,hq,hq0⟩ := d.scalarRestart_exists_representative_score_density_curve
      D DD K hK hD hDD hb hsec hc L rep s x hs ((hsu.trans hut).trans_le ht)
    exact scalarSignedParametrix_chapmanKolmogorov_of_shifted_curve rep.coefficient rep.measurable
      d.amin d.amax d.T d.amin_pos hbounds L hLip s u t x hs hsu hut ht q hq hq0 y
  obtain ⟨c,C,hc0,hC0,hlower⟩ := scalarSignedParametrix_global_gaussian_lower_of_transition
    rep.coefficient rep.measurable d.amin d.amax d.T d.amin_pos hhi hbounds L hLip hnonneg hcompose
  refine ⟨scalarSignedParametrix_measurable rep.coefficient rep.measurable,
    scalarSignedParametrix_continuous_spatial rep.coefficient rep.measurable d.amin d.amax d.T
      d.amin_pos hbounds L hLip,?_,hcompose,c,C,_,4*d.amax,hc0,hC0,?_,by positivity,
    scalarSignedParametrix_global_gaussian_bound rep.coefficient rep.measurable d.amin d.amax d.T
      d.amin_pos hhi hbounds L hLip,hlower⟩
  · intro s t hs hst ht x
    refine ⟨(hiden s t hs hst ht x).1,(hiden s t hs hst ht x).2.2,?_⟩
    intro y
    exact (mul_pos (div_pos hc0 (Real.sqrt_pos.mpr (sub_pos.mpr hst)))
      (Real.exp_pos _)).trans_le (hlower s t x y hs hst ht)
  · exact mul_nonneg (scalarFrozenLeadingBudget_nonneg d.amin d.amax d.T)
      (gaussianTimeGlobalBudget_pos _ d.T).le

end OriginalLSVCoefficientValues
end
end LSV
