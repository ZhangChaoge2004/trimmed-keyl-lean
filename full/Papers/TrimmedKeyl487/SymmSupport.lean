import Papers.TrimmedKeyl487.RowSymmTrace

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem pureOrbitContinuous (d n : ℕ) [NeZero d] :
    Continuous (fun U : Rotation d => tensorPowMatrix (firstFlag U) n) := by
  have he (U : Rotation d) : tensorPowMatrix (firstFlag U) n =
      sectorLift (rowLabel d n) (repAction (rowLabel d n) (firstFlag U)) :=
    pureSector n (by rw [← firstPureState]; exact (firstPure U).state_matrix_rank_le_one)
  simp_rw [he]
  exact (sectorLift (rowLabel d n)).continuous_of_finiteDimensional.comp
    ((repContinuous _).comp (outerContinuous _))

theorem symmSupport (d n : ℕ) [NeZero d] :
    symmetricProjectionMatrix (a:=Fin d) n * schurProjector (rowLabel d n) =
      schurProjector (rowLabel d n) := by
  let S := symmetricProjectionMatrix (a:=Fin d) n
  let F := fun U : Rotation d => tensorPowMatrix (firstFlag U) n
  let L : CMatrix (Word d n) →ₗ[ℂ] CMatrix (Word d n) :=
    { toFun := fun A => S * A
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  have hi : Integrable F (rotations d) :=
    (pureOrbitContinuous d n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (U : Rotation d) : S * F U = F U := by
    unfold F S
    rw [firstOuter,symmetricPureCopies]
  have h : (∫ U, S * F U ∂rotations d) = S * ∫ U, F U ∂rotations d :=
    L.toContinuousLinearMap.integral_comp_comm hi
  simp_rw [he] at h
  unfold F at h
  rw [fullTensorMean,Matrix.mul_smul] at h
  have hne := inv_ne_zero (Nat.cast_ne_zero (R:=ℂ) |>.mpr (sectorDimensionPos (rowLabel d n)).ne')
  exact (smul_right_injective _ hne) h.symm

end
end TrimmedKeyl487
