import Papers.TrimmedKeyl487.PureSector

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem rowTensorMean (n : ℕ) (hj : Jᴴ * J = 1) :
    (∫ W, tensorPowMatrix (planeDraw J W) n ∂rotations b) =
      (sectorDim (rowLabel d n) b : ℂ)⁻¹ •
        (tensorPowMatrix (J * Jᴴ) n * schurProjector (rowLabel d n)) := by
  have hi : Integrable (fun W => repAction (rowLabel d n) (planeDraw J W)) (rotations b) :=
    ((repContinuous _).comp (planeDrawContinuous J)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hl := (sectorLift (rowLabel d n)).toContinuousLinearMap.integral_comp_comm hi
  simp_rw [planeDrawSector n hj]
  refine hl.trans ?_
  rw [rowDrawAverage]
  change sectorLift (rowLabel d n) (_ • _) = _
  rw [map_smul,sectorAction]

end
end TrimmedKeyl487
