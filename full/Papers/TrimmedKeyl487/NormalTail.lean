import Papers.TrimmedKeyl487.GUEMoments
import Mathlib.Probability.Moments.SubGaussian

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace TrimmedKeyl487
noncomputable section
variable {v : ℝ≥0}

theorem normalMirror (v : ℝ≥0) (a : ℝ) :
    (gaussianReal 0 v).real (Ici a) = (gaussianReal 0 v).real (Iic (-a)) := by
  have hm : Measurable (fun x : ℝ => -x) := measurable_id.neg
  have ht := map_measureReal_apply (μ := gaussianReal 0 v) hm (measurableSet_Ici (a := a))
  have he : (fun x : ℝ => -x) ⁻¹' Ici a = Iic (-a) := by
    ext x
    simp
  rw [gaussianReal_map_neg,neg_zero,he] at ht
  exact ht

theorem normalSign (hv : 0 < v) : (gaussianReal 0 v).real (Ici 0) = 1/2 := by
  let : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv.ne'
  have he := normalMirror v 0
  rw [neg_zero] at he
  have hh := measureReal_add_measureReal_compl (μ := gaussianReal 0 v)
    (measurableSet_Ici (a := (0:ℝ)))
  rw [compl_Ici,probReal_univ,
    show (gaussianReal 0 v).real (Iio 0) = (gaussianReal 0 v).real (Iic 0) from
      congrArg ENNReal.toReal (measure_congr Iio_ae_eq_Iic)] at hh
  linarith

theorem normalRight (v : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 v).real (Ici a) ≤ Real.exp (-a^2 / (2*(v:ℝ))) := by
  have h : HasSubgaussianMGF id v (gaussianReal 0 v) := by
    refine ⟨fun t => integrable_exp_mul_gaussianReal t,fun t => ?_⟩
    simp only [mgf_id_gaussianReal,zero_mul,zero_add,le_refl]
  exact h.measure_ge_le ha

theorem normalAbsolute (v : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 v).real {x | a ≤ |x|} ≤ 2 * Real.exp (-a^2 / (2*(v:ℝ))) := by
  have hh : {x : ℝ | a ≤ |x|} ⊆ Ici a ∪ Iic (-a) := by
    intro x hx
    change a ≤ |x| at hx
    rcases le_abs.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (le_neg.mpr h)
  refine (measureReal_mono hh).trans ((measureReal_union_le _ _).trans ?_)
  rw [← normalMirror,two_mul]
  exact add_le_add (normalRight v ha) (normalRight v ha)

theorem normalReadTail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : Ω → ℝ} (hl : Measurable L) (he : μ.map L = gaussianReal 0 v) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {x | a ≤ |L x|} ≤ 2 * Real.exp (-a^2 / (2*(v:ℝ))) := by
  have hs : MeasurableSet {y : ℝ | a ≤ |y|} := measurableSet_le measurable_const
    continuous_abs.measurable
  have hh := map_measureReal_apply (μ := μ) hl hs
  rw [he] at hh
  exact hh.symm.trans_le (normalAbsolute v ha)

end
end TrimmedKeyl487
