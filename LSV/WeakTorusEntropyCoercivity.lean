import LSV.WeakTorusEntropyFibres
import LSV.TorusEntropyCoercivity

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Weighted variation for a merely measurable density, including its zero
set. The weight is integrated against p; no supremum of eta inverse occurs. -/
theorem weak_density_factor_variation_weighted_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p D eta : Ω → ℝ) (hp : 0≤ᵐ[μ] p)
    (heta : ∀ᵐ z ∂μ,eta z≠0) (hz : ∀ᵐ z ∂μ,p z=0 → D z=0)
    (hD : Integrable D μ)
    (hQ : Integrable (fun z => p z/(eta z)^2) μ)
    (hE : Integrable (fun z => (eta z)^2*(D z)^2/p z) μ) :
    (∫ z,|D z| ∂μ)^2 ≤
      (∫ z,p z/(eta z)^2 ∂μ)*(∫ z,(eta z)^2*(D z)^2/p z ∂μ) := by
  let f := fun z => (eta z)⁻¹
  let h := fun z => eta z*|D z|/p z
  have he0 : (fun z => p z*f z*h z) =ᵐ[μ] (fun z => |D z|) := by
    filter_upwards [heta,hz] with z hzeta hzD
    by_cases hzp : p z=0
    · simp [hzp,hzD hzp]
    · dsimp [f,h]
      field_simp
  have he1 : (fun z => p z*(f z)^2) =ᵐ[μ] (fun z => p z/(eta z)^2) := by
    exact ae_of_all _ (fun z => by dsimp [f]; ring)
  have he2 : (fun z => p z*(h z)^2) =ᵐ[μ] (fun z => (eta z)^2*(D z)^2/p z) := by
    filter_upwards [] with z
    by_cases hzp : p z=0
    · simp [hzp]
    · dsimp [h]
      field_simp
      rw [sq_abs]
  have hh := weighted_cauchy_schwarz p f h hp
    (hQ.congr he1.symm) (hD.abs.congr he0.symm) (hE.congr he2.symm)
  rwa [integral_congr_ae he0,integral_congr_ae he1,integral_congr_ae he2] at hh


/-- The logarithmic tangent estimate on a weak fibre allows zeros of p.
The needed W1,1 estimate is proved from its distributional derivative. -/
theorem weak_fibre_entropy_tangent_bound (p D : ℝ → ℝ) (L q R : ℝ)
    (hL : 0<L) (hq : 0<q) (hR : 0<R)
    (hp : IntegrableOn p (Icc 0 L)) (hD : IntegrableOn D (Icc 0 L))
    (hp0 : ∀ᵐ y ∂volume.restrict (Icc 0 L),0≤p y)
    (hm : (∫ y in Icc 0 L,p y)=q)
    (hE : IntegrableOn (fun y => p y*Real.log (p y/q)) (Icc 0 L))
    (hw : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 L →
      -(∫ y,p y*deriv (φ : ℝ → ℝ) y)=∫ y,D y*φ y) :
    (∫ y in Icc 0 L,p y*Real.log (p y/q))≤
      q*Real.log R+q/(L*R)+(∫ y in Icc 0 L,|D y|)/R-q := by
  let V := ∫ y in Icc 0 L,|D y|
  let C := Real.log R+(1/L+V/q)/R-1
  have hb := weak_interval_W11_bound p D L hL hp hD hw
  have hpoint : ∀ᵐ y ∂volume.restrict (Icc 0 L),
      p y*Real.log (p y/q)≤p y*C := by
    filter_upwards [hp0,hb] with y hy hb
    by_cases hz : p y=0
    · simp [hz]
    have hpy : 0<p y := lt_of_le_of_ne hy (Ne.symm hz)
    have ht := log_tangent_upper (p y/q) R (div_pos hpy hq) hR
    rw [hm] at hb
    have hquot := div_le_div_of_nonneg_right hb hq.le
    have he : (q/L+V)/q=1/L+V/q := by field_simp <;> ring
    change p y/q≤(q/L+V)/q at hquot
    rw [he] at hquot
    have hd := div_le_div_of_nonneg_right hquot hR.le
    have hc : Real.log (p y/q)≤C := by dsimp [C]; linarith
    exact mul_le_mul_of_nonneg_left hc hy
  have hi := integral_mono_ae hE (hp.mul_const C) hpoint
  rw [integral_mul_const,hm] at hi
  have he : q*C=q*Real.log R+q/(L*R)+V/R-q := by
    dsimp [C]
    field_simp
    <;> ring
  exact hi.trans_eq he

/-- Coercive logarithmic estimate for a merely weak joint density. The
spatial hypothesis is a weak derivative on almost every factor fibre;
positivity or smoothness of the joint density is not required. -/
theorem weak_conditional_entropy_tangent_bound
    {X : Type*} [MeasurableSpace X] {κ : Measure X} [SFinite κ]
    (p D : X × ℝ → ℝ) (q : X → ℝ) (L R : ℝ) (hL : 0<L) (hR : 0<R)
    (hp : Integrable p (κ.prod (volume.restrict (Icc 0 L))))
    (hD : Integrable D (κ.prod (volume.restrict (Icc 0 L))))
    (hp0 : ∀ᵐ z ∂κ.prod (volume.restrict (Icc 0 L)),0≤p z)
    (hqi : Integrable q κ) (hq : ∀ᵐ x ∂κ,0<q x)
    (hm : ∀ᵐ x ∂κ,(∫ y in Icc 0 L,p (x,y))=q x) (hmass : (∫ x,q x ∂κ)=1)
    (hE : Integrable (fun z => p z*Real.log (p z/q z.1)) (κ.prod (volume.restrict (Icc 0 L))))
    (hw : ∀ᵐ x ∂κ, ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 L →
      -(∫ y,p (x,y)*deriv (φ : ℝ → ℝ) y)=∫ y,D (x,y)*φ y) :
    (∫ z,p z*Real.log (p z/q z.1) ∂κ.prod (volume.restrict (Icc 0 L)))≤
      Real.log R+1/(L*R)+(∫ z,|D z| ∂κ.prod (volume.restrict (Icc 0 L)))/R-1 := by
  let V := fun x => ∫ y in Icc 0 L,|D (x,y)|
  have hVi : Integrable V κ := hD.abs.integral_prod_left
  have hupper : ∀ᵐ x ∂κ, (∫ y in Icc 0 L,p (x,y)*Real.log (p (x,y)/q x))≤
      q x*Real.log R+q x/(L*R)+V x/R-q x := by
    filter_upwards [hp.prod_right_ae,hD.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,hq,hm,
      hE.prod_right_ae,hw] with x hpx hDx hpx0 hqx hmx hEx hwx
    exact weak_fibre_entropy_tangent_bound (fun y => p (x,y)) (fun y => D (x,y))
      L (q x) R hL hqx hR hpx hDx hpx0 hmx hEx hwx
  have hiR := (((hqi.mul_const (Real.log R)).add (hqi.div_const (L*R))).add
    (hVi.div_const R)).sub hqi
  have hh := integral_mono_ae hE.integral_prod_left hiR hupper
  simp only [Pi.sub_apply,Pi.add_apply] at hh
  rw [integral_sub (f:=fun x => q x*Real.log R+q x/(L*R)+V x/R)
      (((hqi.mul_const _).add (hqi.div_const _)).add (hVi.div_const _)) hqi,
    integral_add (f:=fun x => q x*Real.log R+q x/(L*R)) (g:=fun x => V x/R)
      ((hqi.mul_const _).add (hqi.div_const _)) (hVi.div_const _),
    integral_add (f:=fun x => q x*Real.log R) (g:=fun x => q x/(L*R))
      (hqi.mul_const _) (hqi.div_const _),integral_mul_const,integral_div,integral_div,
    hmass,one_mul,← integral_prod _ hD.abs,← integral_prod _ hE] at hh
  exact hh


/-- Moment-based entropy coercivity for a weak density. All fields refer to
that density and its distributional factor derivative. The inverse-factor
moment is retained exactly, rather than replaced by a torus supremum. -/
theorem weak_conditional_entropy_exponential_coercivity
    {X : Type*} [MeasurableSpace X] {κ : Measure X} [SFinite κ]
    (p D eta : X × ℝ → ℝ) (q : X → ℝ) (L : ℝ) (hL : 0<L)
    (hp : Integrable p (κ.prod (volume.restrict (Icc 0 L))))
    (hD : Integrable D (κ.prod (volume.restrict (Icc 0 L))))
    (hp0 : ∀ᵐ z ∂κ.prod (volume.restrict (Icc 0 L)),0≤p z)
    (hqi : Integrable q κ) (hq : ∀ᵐ x ∂κ,0<q x)
    (hm : ∀ᵐ x ∂κ,(∫ y in Icc 0 L,p (x,y))=q x) (hmass : (∫ x,q x ∂κ)=1)
    (hE : Integrable (fun z => p z*Real.log (p z/q z.1)) (κ.prod (volume.restrict (Icc 0 L))))
    (hw : ∀ᵐ x ∂κ, ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 L →
      -(∫ y,p (x,y)*deriv (φ : ℝ → ℝ) y)=∫ y,D (x,y)*φ y)
    (heta : ∀ᵐ z ∂κ.prod (volume.restrict (Icc 0 L)),eta z≠0)
    (hz : ∀ᵐ z ∂κ.prod (volume.restrict (Icc 0 L)),p z=0 → D z=0)
    (hQ : Integrable (fun z => p z/(eta z)^2) (κ.prod (volume.restrict (Icc 0 L))))
    (hI : Integrable (fun z => (eta z)^2*(D z)^2/p z) (κ.prod (volume.restrict (Icc 0 L)))) :
    Real.exp (∫ z,p z*Real.log (p z/q z.1) ∂κ.prod (volume.restrict (Icc 0 L)))≤
      1/L+Real.sqrt ((∫ z,p z/(eta z)^2 ∂κ.prod (volume.restrict (Icc 0 L)))*
        (∫ z,(eta z)^2*(D z)^2/p z ∂κ.prod (volume.restrict (Icc 0 L)))) := by
  let μ := κ.prod (volume.restrict (Icc 0 L))
  let Q := ∫ z,p z/(eta z)^2 ∂μ
  let I := ∫ z,(eta z)^2*(D z)^2/p z ∂μ
  let V := ∫ z,|D z| ∂μ
  let H := ∫ z,p z*Real.log (p z/q z.1) ∂μ
  have hQ0 : 0≤Q := integral_nonneg_of_ae (hp0.mono
    (fun z h => div_nonneg h (sq_nonneg _)))
  have hI0 : 0≤I := integral_nonneg_of_ae (hp0.mono
    (fun z h => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) h))
  have hVI : V^2≤Q*I := weak_density_factor_variation_weighted_bound p D eta hp0 heta hz hD hQ hI
  have hV : V≤Real.sqrt (Q*I) := by
    nlinarith [Real.sq_sqrt (mul_nonneg hQ0 hI0),Real.sqrt_nonneg (Q*I)]
  let R := 1/L+Real.sqrt (Q*I)
  have hR : 0<R := add_pos_of_pos_of_nonneg (one_div_pos.mpr hL) (Real.sqrt_nonneg _)
  have ht := weak_conditional_entropy_tangent_bound p D q L R hL hR hp hD hp0 hqi hq hm hmass hE hw
  change H≤Real.log R+1/(L*R)+V/R-1 at ht
  have he : 1/(L*R)+V/R=(1/L+V)/R := by field_simp <;> ring
  have hb : 1/(L*R)+V/R≤1 := by
    rw [he]
    exact (div_le_one hR).mpr (add_le_add_right hV _)
  have hH : H≤Real.log R := by linarith
  exact (Real.exp_le_exp.mpr hH).trans_eq (Real.exp_log hR)

/-- The scalar threshold conversion used after the preceding weak estimate.
The coefficient 4 depends on the same inverse moment and total dissipation. -/
theorem weak_entropy_threshold_of_exponential_bound (H L Q I A : ℝ)
    (hL : 1≤L) (hQ : 0≤Q) (hI : 0≤I) (hIA : I≤A)
    (hE : Real.exp H≤1/L+Real.sqrt (Q*I)) (hH : Real.log 2≤H) :
    Real.exp (2*H)≤4*Q*A := by
  have hL0 : 0<L := by linarith
  have h2 : 2≤Real.exp H := by
    have hh := Real.exp_le_exp.mpr hH
    rwa [Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
  have hLinv : 1/L≤1 := (div_le_one hL0).mpr hL
  have hhalf : Real.exp H/2≤Real.sqrt (Q*I) := by linarith
  have hsq := Real.sq_sqrt (mul_nonneg hQ hI)
  have hbound : (Real.exp H)^2≤4*(Q*I) := by
    nlinarith [Real.exp_pos H,Real.sqrt_nonneg (Q*I)]
  have hprod := mul_le_mul_of_nonneg_left hIA hQ
  have he2 : Real.exp (2*H)=(Real.exp H)^2 := by
    rw [show 2*H=H+H by ring,Real.exp_add]; ring
  rw [he2]
  nlinarith

end
end LSV
