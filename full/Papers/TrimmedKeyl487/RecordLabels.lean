import Papers.TrimmedKeyl487.CasimirTrace

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {d b r n : ℕ} {Y : Type} [MeasurableSpace Y] (M : GeneralPOVM Y (Word d n))

def labelCasimir (r : ℕ) (a : Diagram d n) : ℝ :=
  if ha : ∀ p, shapeGrid a p ≤ r then casimirPairs (rows (projectedShape a ha)) else 0

theorem labelCasimirEmbedded (h : r ≤ d) (a : Diagram r n) :
    labelCasimir r (embeddedShape h a) = casimirPairs (rows a) := by
  rw [labelCasimir,dite_eq_left (embeddedFits h a),embeddedInverse]

variable [NeZero d] [NeZero b] (h : b ≤ d) (k : r ≤ b)

theorem recordLabels (hr : 0 < r) (a : Diagram d n) :
    ((recordPrior M r).map Prod.fst).real {a} =
      ∑ u : Diagram r n, if embeddedShape (k.trans h) u = a then
        (physicalWeight u ((r : ℝ)⁻¹ • (1 : CMatrix (Fin r)))).re else 0 := by
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton a),
    ← recordMarginal M h k hr (measurable_fst (measurableSet_singleton a))]
  have hx (U : Rotation d) (W : Rotation b) :
      experimentBorn M (Prod.fst ⁻¹' {a}) h k U W =
        ∑ u : Diagram r n, if embeddedShape (k.trans h) u = a then
          (physicalWeight u ((r : ℝ)⁻¹ • (1 : CMatrix (Fin r)))).re else 0 := by
    rw [experimentBorn,(nestedLabelLaw M h k hr U W a).2.2,Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split <;> rfl
  simp only [hx,integral_const,probReal_univ,one_smul]

include h k in
theorem recordLabelIntegrable (hr : 0 < r) (C : Diagram d n → ℝ) :
    Integrable (fun z : Record d n Y => C z.1) (recordPrior M r) := by
  let := marginalProbability M h k hr
  have hi : Integrable C ((recordPrior M r).map Prod.fst) := Integrable.of_finite
  exact (integrable_map_measure hi.aestronglyMeasurable measurable_fst.aemeasurable).mp hi

theorem recordLabelMean (hr : 0 < r) (C : Diagram d n → ℝ) :
    (∫ z, C z.1 ∂recordPrior M r) =
      ∑ u : Diagram r n, C (embeddedShape (k.trans h) u) *
        (physicalWeight u ((r : ℝ)⁻¹ • (1 : CMatrix (Fin r)))).re := by
  let := marginalProbability M h k hr
  have hi : Integrable C ((recordPrior M r).map Prod.fst) := Integrable.of_finite
  rw [← integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable,integral_fintype hi]
  simp only [recordLabels M h k hr,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (embeddedShape (k.trans h) u)]
  · simp [mul_comm]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

include h k in
theorem recordCasimir (hr : 0 < r) :
    (∫ z, labelCasimir r z.1 ∂recordPrior M r) =
      (n : ℝ)*r + n*((n : ℝ)-1)/r := by
  rw [recordLabelMean M h k hr (labelCasimir r)]
  simp only [labelCasimirEmbedded]
  exact casimirMixed hr n

end
end TrimmedKeyl487
