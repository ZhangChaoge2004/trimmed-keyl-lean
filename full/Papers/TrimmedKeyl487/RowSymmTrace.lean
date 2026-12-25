import Papers.TrimmedKeyl487.RowBinomial
import Papers.TrimmedKeyl487.FullTensorMean

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

omit [NeZero d] in
theorem sectorLiftTr (a : Diagram d n) (X : CMatrix (RepIndex a)) :
    (sectorLift a X).trace = multiplicity a • X.trace := by
  change (∑ j, jointEmbedding a j * X * (jointEmbedding a j)ᴴ).trace = _
  have ht (j : Fin (multiplicity a)) :
      (jointEmbedding a j * X * (jointEmbedding a j)ᴴ).trace = X.trace := by
    rw [trace_mul_cycle,jointIso,Matrix.one_mul]
  rw [trace_sum]
  simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin]

theorem rowSymmTrace (d n : ℕ) [NeZero d] :
    (schurProjector (rowLabel d n)).trace =
      (symmetricProjectionMatrix (a:=Fin d) n).trace := by
  rw [← sectorLiftOne,sectorLiftTr,(rowMultiplicity d n).1,one_smul,trace_one,
    ← sectorDimFull,rowBinomial n le_rfl,symmetricProjectionMatrix_trace_eq_profile_card,
    tensorPowerProfile_card_eq_choose,Fintype.card_fin]

end
end TrimmedKeyl487
