import Papers.TrimmedKeyl487.SectorAction

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem pureSector (n : ℕ) {X : CMatrix (Fin d)} (hr : X.rank ≤ 1) :
    tensorPowMatrix X n = sectorLift (rowLabel d n) (repAction (rowLabel d n) X) := by
  rw [← sectorTotal X n,Finset.sum_eq_single (rowLabel d n)]
  · intro a _ ha
    rw [outsideRow hr ha,map_zero]
  · simp

theorem planeDrawSector (n : ℕ) (hj : Jᴴ * J = 1) (W : Rotation b) :
    tensorPowMatrix (planeDraw J W) n =
      sectorLift (rowLabel d n) (repAction (rowLabel d n) (planeDraw J W)) := by
  apply pureSector
  rw [← planeKetState hj]
  exact (planeKet hj W).state_matrix_rank_le_one

end
end TrimmedKeyl487
