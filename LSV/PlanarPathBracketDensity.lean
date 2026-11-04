import LSV.PlanarPathMartingaleTime
import LSV.LocalizedBracketNormalization

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- A Borel coefficient along the canonical planar coordinate process is
progressive, without continuity in time. -/
theorem planarPathCoefficient_progressive (T : ℝ) (c : ℝ×(ℝ×ℝ)→ℝ)
    (hc : Measurable c) : IsStronglyProgressive (planarNaturalPathFiltration T)
      (fun t f=>c (t.1,f t)) := by
  have hz : StronglyAdapted (planarNaturalPathFiltration T)
      (fun t (f : C(Icc (0:ℝ) T,ℝ×ℝ))=>f t) := by
    exact Filtration.stronglyAdapted_natural (u:=fun t (f:C(Icc (0:ℝ) T,ℝ×ℝ))=>f t)
      (fun t=>(by fun_prop : Continuous (fun f:C(Icc (0:ℝ) T,ℝ×ℝ)=>f t)).stronglyMeasurable)
  have hp:=hz.isStronglyProgressive_of_continuous (fun f=>f.continuous)
  intro t
  have he : @Measurable (Iic t×C(Icc (0:ℝ) T,ℝ×ℝ)) (ℝ×ℝ)
      (Subtype.instMeasurableSpace.prod (planarNaturalPathFiltration T t)) inferInstance
      (fun p=>p.2 p.1.1):=(hp t).measurable
  have ht : @Measurable (Iic t×C(Icc (0:ℝ) T,ℝ×ℝ)) ℝ
      (Subtype.instMeasurableSpace.prod (planarNaturalPathFiltration T t)) inferInstance
      (fun p=>p.1.1.1):=measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)
  exact (hc.comp (ht.prodMk he)).stronglyMeasurable

/-- Ellipticity gives both positive diagonal entries and a normalized
correlation bounded by one, from the original quadratic form. -/
theorem planar_elliptic_correlation (A C E ε : ℝ) (hε : 0<ε)
    (h : ∀u v : ℝ,ε*(u^2+v^2)≤A*u^2+2*C*u*v+E*v^2) :
    ε≤A ∧ ε≤E ∧ |C/(Real.sqrt A*Real.sqrt E)|≤1 := by
  have hA : ε≤A:=by simpa using h 1 0
  have hE : ε≤E:=by simpa using h 0 1
  have ha:=hε.trans_le hA
  have he:=hε.trans_le hE
  have hp:= (planar_elliptic_pivots A C E ε hε h).2
  have hc : C^2≤A*E := by
    have hh:=(div_le_iff₀ ha).mp (show C^2/A≤E by linarith)
    nlinarith
  have hs : 0<Real.sqrt A*Real.sqrt E:=mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr he)
  have hs2 : (Real.sqrt A*Real.sqrt E)^2=A*E:=by
    rw [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt he.le]
  have habs : |C|≤Real.sqrt A*Real.sqrt E:=
    (sq_le_sq₀ (abs_nonneg _) hs.le).mp (by simpa only [sq_abs,hs2] using hc)
  refine ⟨hA,hE,?_⟩
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,one_mul]
  exact habs

namespace PlanarCoefficientField

/-- Values on bad time sections are repaired pointwise, while the actual
integrated covariance is preserved. This makes positive-driver normalization
legitimate without strengthening a.e. ellipticity to pointwise ellipticity. -/
def positiveDiagonal (d : PlanarCoefficientField) (ε : ℝ) (i : Fin 2)
    (w : ℝ×(ℝ×ℝ)) : ℝ := max ε (d.covariance (if i=0 then 0 else 2) w)

def normalizedCorrelation (d : PlanarCoefficientField) (ε : ℝ)
    (w : ℝ×(ℝ×ℝ)) : ℝ :=
  max (-1) (min 1 (d.covariance 1 w/
    (Real.sqrt (d.positiveDiagonal ε 0 w)*Real.sqrt (d.positiveDiagonal ε 1 w))))

theorem positiveDiagonal_measurable (d : PlanarCoefficientField) (ε : ℝ) (i : Fin 2) :
    Measurable (d.positiveDiagonal ε i) :=
  measurable_const.max (d.covariance_measurable _)

theorem positiveDiagonal_positive (d : PlanarCoefficientField) (ε : ℝ) (hε : 0<ε)
    (i : Fin 2) (w : ℝ×(ℝ×ℝ)) : 0<d.positiveDiagonal ε i w :=
  hε.trans_le (le_max_left _ _)

theorem normalizedCorrelation_measurable (d : PlanarCoefficientField) (ε : ℝ) :
    Measurable (d.normalizedCorrelation ε) :=
  measurable_const.max (measurable_const.min ((d.covariance_measurable 1).div
    ((d.positiveDiagonal_measurable ε 0).sqrt.mul (d.positiveDiagonal_measurable ε 1).sqrt)))

theorem normalizedCorrelation_bound (d : PlanarCoefficientField) (ε : ℝ)
    (w : ℝ×(ℝ×ℝ)) : |d.normalizedCorrelation ε w|≤1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem normalized_covariance_actual (d : PlanarCoefficientField)
    (ε : ℝ) (hε : 0<ε)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) :
    ∀ᵐs∂volume,∀z,
      (∀i : Fin 2,d.positiveDiagonal ε i (s,z)=d.covariance (if i=0 then 0 else 2) (s,z)) ∧
      d.normalizedCorrelation ε (s,z)*Real.sqrt (d.positiveDiagonal ε 0 (s,z))*
        Real.sqrt (d.positiveDiagonal ε 1 (s,z))=d.covariance 1 (s,z) := by
  filter_upwards [hell] with s hs
  intro z
  obtain ⟨hA,hE,hρ⟩:=planar_elliptic_correlation _ _ _ ε hε (hs z)
  have hd (i : Fin 2):d.positiveDiagonal ε i (s,z)=d.covariance (if i=0 then 0 else 2) (s,z):=by
    fin_cases i <;> simp [positiveDiagonal,max_eq_right,hA,hE]
  refine ⟨hd,?_⟩
  have hp : 0<Real.sqrt (d.covariance 0 (s,z))*Real.sqrt (d.covariance 2 (s,z)):=
    mul_pos (Real.sqrt_pos.mpr (hε.trans_le hA)) (Real.sqrt_pos.mpr (hε.trans_le hE))
  simp only [normalizedCorrelation,hd,show (0:Fin 2)=0 from rfl,ite_true,
    show ¬(1:Fin 2)=0 by decide,ite_false]
  rw [min_eq_right (abs_le.mp hρ).2,max_eq_right (abs_le.mp hρ).1,mul_assoc]
  exact div_mul_cancel₀ _ hp.ne'

end PlanarCoefficientField
end
end LSV
