import LSV.LocalizedPredictableIntegralConstruction
import LSV.LocalizedPredictableDifferentiation
import Mathlib.Probability.Process.Predictable

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Constant continuation at the two endpoints of a process on the horizon. -/
def progressiveRealExtension (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (U : Icc (0:ℝ) d.T→Ω→ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  U (scalarTimeClamp d.T hT s) ω

/-- The coefficient at a grid point is the average over the preceding cell.
It therefore only uses information already available at that grid point. -/
def predictablePastAverage (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (U : Icc (0:ℝ) d.T→Ω→ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  (d.scalarEulerMesh n)⁻¹ * ∫s in
    Ioc ((d.scalarNormalizationGrid hT n k).1-d.scalarEulerMesh n)
      (d.scalarNormalizationGrid hT n k).1,d.progressiveRealExtension hT U s ω

theorem progressiveRealExtension_measurable
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U) :
    Measurable (fun w : ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2) := by
  let tT:Icc (0:ℝ) d.T:=⟨d.T,hT,le_rfl⟩
  have hm : @Measurable (ℝ×Ω) (Iic tT×Ω)
      ((inferInstance : MeasurableSpace ℝ).prod (ℱ tT))
      ((inferInstance : MeasurableSpace (Iic tT)).prod (ℱ tT))
      (fun w=>(⟨scalarTimeClamp d.T hT w.1,(scalarTimeClamp d.T hT w.1).2.2⟩,w.2)) :=
    (((scalarTimeClamp d.T hT).measurable.comp measurable_fst).subtype_mk).prodMk measurable_snd
  exact (((hU tT).comp_measurable hm).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le tT)))).measurable

theorem predictablePastAverage_adapted
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U) (n k : ℕ) :
    StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT n k)] (d.predictablePastAverage hT U n k) := by
  let t:=d.scalarNormalizationGrid hT n k
  let G:=fun s ω=>U (min (scalarTimeClamp d.T hT s) t) ω
  have hm : @Measurable (ℝ×Ω) (Iic t×Ω)
      ((inferInstance : MeasurableSpace ℝ).prod (ℱ t))
      ((inferInstance : MeasurableSpace (Iic t)).prod (ℱ t))
      (fun w=>(⟨min (scalarTimeClamp d.T hT w.1) t,by exact min_le_right (scalarTimeClamp d.T hT w.1) t⟩,w.2)) :=
    (((scalarTimeClamp d.T hT).measurable.comp measurable_fst).min measurable_const).subtype_mk.prodMk measurable_snd
  have hG : StronglyMeasurable[((inferInstance : MeasurableSpace ℝ).prod (ℱ t))]
      (fun w : ℝ×Ω=>G w.1 w.2) := (hU t).comp_measurable hm
  letI : MeasurableSpace Ω := ℱ t
  have hi:StronglyMeasurable[ℱ t] (fun ω=>(d.scalarEulerMesh n)⁻¹ *
      ∫s in Ioc (t.1-d.scalarEulerMesh n) t.1,G s ω) :=
    stronglyMeasurable_const.mul hG.integral_prod_left'
  have he : (fun ω=>(d.scalarEulerMesh n)⁻¹ *
      ∫s in Ioc (t.1-d.scalarEulerMesh n) t.1,G s ω)=d.predictablePastAverage hT U n k := by
    funext ω
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change U (min (scalarTimeClamp d.T hT s) t) ω=U (scalarTimeClamp d.T hT s) ω
    rw [min_eq_left]
    change max 0 (min d.T s)≤t.1
    exact max_le t.2.1 ((min_le_right _ _).trans hs.2)
  exact he ▸ hi

theorem predictablePastAverage_bound
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (U : Icc (0:ℝ) d.T→Ω→ℝ) (C : ℝ) (hC : 0≤C)
    (hU : ∀s ω,|U s ω|≤C) (n k : ℕ) (ω : Ω) :
    |d.predictablePastAverage hT.le U n k ω|≤C := by
  have hh:=d.scalarEulerMesh_pos hT n
  unfold predictablePastAverage
  rw [abs_mul,abs_inv,abs_of_pos hh]
  have hi:=norm_integral_le_of_norm_le_const (μ:=volume.restrict
    (Ioc ((d.scalarNormalizationGrid hT.le n k).1-d.scalarEulerMesh n)
      (d.scalarNormalizationGrid hT.le n k).1))
    (f:=fun s=>d.progressiveRealExtension hT.le U s ω) (ae_of_all _ (fun s=>hU _ ω))
  have hm : (volume.restrict (Ioc ((d.scalarNormalizationGrid hT.le n k).1-d.scalarEulerMesh n)
      (d.scalarNormalizationGrid hT.le n k).1)).real univ=d.scalarEulerMesh n := by
    simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_sub_cancel,
      ENNReal.toReal_ofReal hh.le]
  rw [hm,Real.norm_eq_abs] at hi
  calc _ ≤ (d.scalarEulerMesh n)⁻¹*(C*d.scalarEulerMesh n) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hh.le)
    _ = C := by field_simp

/-- The delayed adapted averages converge at almost every time along every
sample. This deterministic assertion uses only measurability and boundedness. -/
theorem predictablePastAverage_ae_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (C : ℝ) (hC : 0≤C) (hb : ∀s ω,|U s ω|≤C) (ω : Ω) :
    ∀ᵐs∂volume.restrict (Ioc 0 d.T),
      Tendsto (fun n=>d.uniformStepField n (d.predictablePastAverage hT.le U n) s ω)
        atTop (𝓝 (d.progressiveRealExtension hT.le U s ω)) := by
  have hf : LocallyIntegrable (fun s=>d.progressiveRealExtension hT.le U s ω) volume :=
    ((show Continuous (fun _ : ℝ=>C) from continuous_const).locallyIntegrable (μ:=volume)).mono
      (((d.progressiveRealExtension_measurable hT.le ℱ U hU).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (ae_of_all _ (fun s=>by simpa only [Real.norm_eq_abs,abs_of_nonneg hC,progressiveRealExtension] using hb (scalarTimeClamp d.T hT.le s) ω))
  filter_upwards [ae_restrict_of_ae (ae_tendsto_previous_interval_average _ hf),
    ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne d.T)] with s hs htime hne
  have hsi:s∈Ico 0 d.T:=⟨htime.1.le,htime.2.lt_of_ne hne⟩
  let b:=fun n=>(d.scalarNormalizationGrid hT.le n (d.scalarNormalizationCellIndex n s)).1
  let a:=fun n=>b n-d.scalarEulerMesh n
  have hlen (n : ℕ) : b n-a n=d.scalarEulerMesh n:=by dsimp [a]; ring
  have hbx (n : ℕ) : b n≤s := (d.scalarNormalizationCellIndex_bounds hT n s hsi).2.1
  have hxb (n : ℕ) : s≤b n+(b n-a n) := by
    rw [hlen]
    have hi:=d.scalarNormalizationCellIndex_bounds hT n s hsi
    have hc:=d.scalarNormalizationGrid_cell hT n _ hi.1
    change s≤(d.scalarNormalizationGrid hT.le n (d.scalarNormalizationCellIndex n s)).1+d.scalarEulerMesh n
    linarith [hi.2.2]
  have havg:=hs a b (fun n=>by have h:=d.scalarEulerMesh_pos hT n; rw [←hlen n] at h; exact sub_pos.mp h)
    hbx hxb (by simpa only [hlen] using d.scalarEulerMesh_tendsto_zero)
  simpa only [uniformStepField,predictablePastAverage,hlen,a,b] using havg

end OriginalLSVCoefficientValues
end
end LSV
