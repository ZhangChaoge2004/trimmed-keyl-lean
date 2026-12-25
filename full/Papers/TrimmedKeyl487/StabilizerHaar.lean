import Papers.TrimmedKeyl487.StabilizerCompact

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

@[instance_reducible] def stabilizerMeas : MeasurableSpace (rowStabilizer h) := borel _
attribute [local instance] stabilizerMeas stabilizerCompact

theorem stabilizerBorel : BorelSpace (rowStabilizer h) := ⟨rfl⟩
attribute [local instance] stabilizerBorel
variable [NeZero d]

def stabilizerHaar : Measure (rowStabilizer h) :=
  haarMeasure (⊤ : PositiveCompacts (rowStabilizer h))

theorem stabilizerProb : IsProbabilityMeasure (stabilizerHaar h) := by
  constructor
  exact haarMeasure_self (K₀ := (⊤ : PositiveCompacts (rowStabilizer h)))

theorem stabilizerHaarMeasure : IsHaarMeasure (stabilizerHaar h) := isHaarMeasure_haarMeasure _

theorem stabilizerRight : (stabilizerHaar h).IsMulRightInvariant := by
  let _ := stabilizerProb h
  let _ := stabilizerHaarMeasure h
  constructor
  intro g
  exact isHaarMeasure_eq_of_isProbabilityMeasure ((stabilizerHaar h).map (·*g)) (stabilizerHaar h)

end
end TrimmedKeyl487
