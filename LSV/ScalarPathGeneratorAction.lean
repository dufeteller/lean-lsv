import LSV.ScalarContinuousPathLimit

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarTimeClamp (T : ℝ) (hT : 0≤T) : C(ℝ,Icc (0:ℝ) T) :=
  ⟨fun s=>⟨max 0 (min T s),⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩⟩,by fun_prop⟩

/-- Integrated scalar generator with g=phi''-phi'. No time regularity is built in. -/
def scalarPathAction (a : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (T : ℝ) (hT : 0≤T)
    (t : ℝ) (z : C(Icc (0:ℝ) T,ℝ)) : ℝ :=
  (1/2:ℝ)*∫ s in Ioc 0 t,a (s,z (scalarTimeClamp T hT s))*g (z (scalarTimeClamp T hT s))

theorem scalarPathAction_integrable (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (g : ℝ → ℝ) (hg : Measurable g) (A B : ℝ)
    (haB : ∀ sx,|a sx|≤A) (hgB : ∀ x,|g x|≤B)
    (T : ℝ) (hT : 0≤T) (t : ℝ) (z : C(Icc (0:ℝ) T,ℝ)) :
    IntegrableOn (fun s=>a (s,z (scalarTimeClamp T hT s))*g (z (scalarTimeClamp T hT s))) (Ioc 0 t) := by
  have hA : 0≤A := (abs_nonneg (a (0,0))).trans (haB (0,0))
  have hB : 0≤B := (abs_nonneg (g 0)).trans (hgB 0)
  have hz : Measurable (fun s=>z (scalarTimeClamp T hT s)) := by fun_prop
  apply Integrable.mono' (integrable_const (A*B))
    (((ha.comp (measurable_id.prodMk hz)).mul (hg.comp hz)).aestronglyMeasurable)
  exact ae_of_all _ (fun s=>by
    change ‖a (s,z (scalarTimeClamp T hT s))*g (z (scalarTimeClamp T hT s))‖≤A*B
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (haB _) (hgB _) (abs_nonneg _) hA)

theorem scalarPathAction_bound (a : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (A B : ℝ)
    (haB : ∀ sx,|a sx|≤A) (hgB : ∀ x,|g x|≤B)
    (T : ℝ) (hT : 0≤T) (t : ℝ) (ht : 0≤t) (z : C(Icc (0:ℝ) T,ℝ)) :
    |scalarPathAction a g T hT t z|≤t*A*B/2 := by
  have hA : 0≤A := (abs_nonneg (a (0,0))).trans (haB (0,0))
  have hn := norm_integral_le_of_norm_le_const (μ:=volume.restrict (Ioc 0 t))
    (ae_of_all _ (fun s=>show ‖a (s,z (scalarTimeClamp T hT s))*g (z (scalarTimeClamp T hT s))‖≤A*B by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (haB _) (hgB _) (abs_nonneg _) hA))
  simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal ht,Real.norm_eq_abs] at hn
  unfold scalarPathAction
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  nlinarith

/-- The integrated generator is Lipschitz in the uniform path norm although
the coefficient is only Borel in time. The spatial bound holds outside one
common null set of times, as supplied by the original weak derivatives. -/
theorem scalarPathAction_dist_bound (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (g : ℝ → ℝ) (A B : ℝ) (Ka Kg : ℝ≥0)
    (haB : ∀ sx,|a sx|≤A) (hgB : ∀ x,|g x|≤B) (hgLip : LipschitzWith Kg g)
    (T : ℝ) (hT : 0≤T) (t : ℝ) (ht : 0≤t)
    (hLip : ∀ᵐ s ∂volume.restrict (Ioc 0 t),LipschitzWith Ka (fun x=>a (s,x)))
    (z w : C(Icc (0:ℝ) T,ℝ)) :
    dist (scalarPathAction a g T hT t z) (scalarPathAction a g T hT t w)≤
      (t/2*((Ka:ℝ)*B+A*(Kg:ℝ)))*dist z w := by
  have hA : 0≤A := (abs_nonneg (a (0,0))).trans (haB (0,0))
  have hB : 0≤B := (abs_nonneg (g 0)).trans (hgB 0)
  have hb : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      ‖a (s,z (scalarTimeClamp T hT s))*g (z (scalarTimeClamp T hT s))-
        a (s,w (scalarTimeClamp T hT s))*g (w (scalarTimeClamp T hT s))‖≤
          ((Ka:ℝ)*B+A*(Kg:ℝ))*dist z w := by
    filter_upwards [hLip] with s hs
    let x := z (scalarTimeClamp T hT s)
    let y := w (scalarTimeClamp T hT s)
    have hxy : dist x y≤dist z w := ContinuousMap.dist_apply_le_dist _
    have ha' := (hs.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hxy Ka.coe_nonneg)
    have hg' := (hgLip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hxy Kg.coe_nonneg)
    change ‖a (s,x)*g x-a (s,y)*g y‖≤_
    rw [Real.norm_eq_abs]
    have he : a (s,x)*g x-a (s,y)*g y=(a (s,x)-a (s,y))*g x+a (s,y)*(g x-g y) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    simp only [Real.dist_eq] at ha' hg'
    have h1 := mul_le_mul ha' (hgB x) (abs_nonneg _) (mul_nonneg Ka.coe_nonneg dist_nonneg)
    have h2 := mul_le_mul (haB (s,y)) hg' (abs_nonneg _) hA
    nlinarith
  have hn := norm_integral_le_of_norm_le_const hb
  simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal ht,Real.norm_eq_abs] at hn
  rw [Real.dist_eq]
  unfold scalarPathAction
  rw [← mul_sub,← integral_sub
    (scalarPathAction_integrable a ha g hgLip.continuous.measurable A B haB hgB T hT t z)
    (scalarPathAction_integrable a ha g hgLip.continuous.measurable A B haB hgB T hT t w),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  nlinarith

namespace OriginalLSVCoefficientValues

/-- The regularity needed for passage of the time-integrated generator to the
path-law limit follows from H1 itself; no time continuity is added. -/
theorem original_scalar_path_action_continuous (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
    (g : ℝ → ℝ) (B : ℝ) (Kg : ℝ≥0) (hgB : ∀ x,|g x|≤B) (hgLip : LipschitzWith Kg g)
    (t : ℝ) (ht : 0≤t) :
    Continuous (scalarPathAction (extendedFactorDiffusion d.T d.amin d.a) g d.T hT t) := by
  obtain ⟨C,_,hL⟩ := original_scalar_spatial_lipschitz d.T d.amin d.amax K d.amin_pos
    d.amin_le_amax hK d.a D DD d.a_measurable hD hDD d.a_bounds hb hsec hc
  have hLe : ∀ᵐ s ∂volume,LipschitzWith C (fun x=>extendedFactorDiffusion d.T d.amin d.a (s,x)) := by
    have he := (ae_restrict_iff' measurableSet_Icc).mp hL
    filter_upwards [he] with s hs
    by_cases hs' : s∈Icc 0 d.T
    · simpa only [extendedFactorDiffusion,ite_eq_left hs'] using (hs hs').1
    · simpa only [extendedFactorDiffusion,ite_eq_right hs'] using
        (LipschitzWith.const d.amin).weaken (show 0≤C from bot_le)
  have haB : ∀ sx,|extendedFactorDiffusion d.T d.amin d.a sx|≤d.amax := by
    intro sx
    have he := local_variance_time_extension_bounds d.T d.amin d.amax
      d.amin_le_amax d.a d.a_bounds sx
    rw [abs_of_nonneg (d.amin_pos.le.trans he.1)]
    exact he.2
  have hA : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  have hB : 0≤B := (abs_nonneg (g 0)).trans (hgB 0)
  apply LipschitzWith.continuous (K:=⟨t/2*((C:ℝ)*B+d.amax*(Kg:ℝ)),by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro z w
  exact scalarPathAction_dist_bound _
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable)
    g d.amax B C Kg haB hgB hgLip d.T hT t ht
    (hLe.filter_mono (ae_restrict_le (s:=Ioc 0 t))) z w

/-- Weak convergence of path laws passes the time-integrated original
generator to the limit. This supplies the integral term of the martingale
problem; the martingale identities themselves are still a separate step. -/
theorem original_scalar_path_action_tendsto (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
    (g : ℝ → ℝ) (B : ℝ) (Kg : ℝ≥0) (hgB : ∀ x,|g x|≤B) (hgLip : LipschitzWith Kg g)
    (t : ℝ) (ht : 0≤t)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (P_n : ℕ → ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) (hp : Tendsto P_n atTop (𝓝 P)) :
    Tendsto (fun n=>∫ z,scalarPathAction (extendedFactorDiffusion d.T d.amin d.a) g d.T hT t z
      ∂(P_n n:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop
      (𝓝 (∫ z,scalarPathAction (extendedFactorDiffusion d.T d.amin d.a) g d.T hT t z
        ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))) := by
  have hcont := d.original_scalar_path_action_continuous hT D DD K hK hD hDD hb hsec hc
    g B Kg hgB hgLip t ht
  have haB : ∀ sx,|extendedFactorDiffusion d.T d.amin d.a sx|≤d.amax := by
    intro sx
    have he := local_variance_time_extension_bounds d.T d.amin d.amax
      d.amin_le_amax d.a d.a_bounds sx
    rw [abs_of_nonneg (d.amin_pos.le.trans he.1)]
    exact he.2
  let F : C(Icc (0:ℝ) d.T,ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨scalarPathAction (extendedFactorDiffusion d.T d.amin d.a) g d.T hT t,hcont⟩ (t*d.amax*B)
    (fun z w=>by
      have hz := scalarPathAction_bound _ g d.amax B haB hgB d.T hT t ht z
      have hw := scalarPathAction_bound _ g d.amax B haB hgB d.T hT t ht w
      change dist (scalarPathAction _ _ _ _ _ z) (scalarPathAction _ _ _ _ _ w)≤_
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith))
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).continuousAt.tendsto.comp hp

end OriginalLSVCoefficientValues
end
end LSV
