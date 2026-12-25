import Papers.TrimmedKeyl487.FlowBasis
import Papers.TrimmedKeyl487.LabelMass
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace TrimmedKeyl487
noncomputable section

abbrev Rotation (d : ℕ) := unitary (CMatrix (Fin d))

theorem rotationCompact (d : ℕ) [NeZero d] : CompactSpace (Rotation d) :=
  TKBounds.flagUnitaryCompact d

attribute [local instance] rotationCompact
scoped instance rotationMeas {d : ℕ} : MeasurableSpace (Rotation d) := borel _
scoped instance rotationBorel {d : ℕ} : BorelSpace (Rotation d) := ⟨rfl⟩

def rotations (d : ℕ) [NeZero d] : Measure (Rotation d) := TKBounds.flagHaar d

instance rotationsProb (d : ℕ) [NeZero d] : IsProbabilityMeasure (rotations d) :=
  TKBounds.flagHaarProbability d

instance rotationsHaar (d : ℕ) [NeZero d] : IsHaarMeasure (rotations d) :=
  isHaarMeasure_haarMeasure _

instance rotationsRight (d : ℕ) [NeZero d] : (rotations d).IsMulRightInvariant :=
  TKBounds.flagHaarRight d

open scoped Matrix.Norms.Operator
attribute [local instance] matrixContinuousENorm
variable {d n : ℕ}
theorem repContinuous (a : Diagram d n) : Continuous (repAction a) := by
  apply continuous_matrix
  intro i j
  exact continuous_iff_continuousAt.mpr fun _ =>
    (repHolomorphic a i j _ (Set.mem_univ _)).continuousAt

theorem commutingScalar (a : Diagram d n) (X : CMatrix (RepIndex a))
    (hc : ∀ U : Rotation d, X * repAction a U.val = repAction a U.val * X) :
    ∃ c : ℂ, X = c • (1 : CMatrix (RepIndex a)) := by
  let _ : Nonempty (RepIndex a) := ⟨⟨0,modelDimPos _⟩⟩
  obtain ⟨c,hc'⟩ := Module.End.exists_eigenvalue X.mulVecLin
  apply Module.End.hasEigenvalue_iff.mp at hc'
  have ht := repIrreducible a _ (by
    intro U hu x hx
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hx ⊢
    rw [mulVec_mulVec,hc ⟨U,hu⟩,← mulVec_mulVec,hx,mulVec_smul]) hc'
  refine ⟨c,Matrix.ext_of_mulVec_single ?_⟩
  intro i
  have hi : Pi.single i (1:ℂ) ∈ Module.End.eigenspace X.mulVecLin c := by simp [ht]
  rw [Module.End.mem_eigenspace_iff,mulVecLin_apply] at hi
  rw [smul_mulVec,one_mulVec,hi]

end
end TrimmedKeyl487
