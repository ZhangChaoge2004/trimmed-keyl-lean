import Papers.TrimmedKeyl487.FirstColumn

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} [NeZero d]

theorem rowAmplitude (n : ℕ) (U : Rotation d) :
    flagAmplitude (heights (rowLabel d n)) (firstFlag U * U.val) =
      flagAmplitude (heights (rowLabel d n)) U.val := by
  funext I
  refine Finset.prod_congr rfl fun b _ => ?_
  unfold columnMinor
  congr 1
  ext i j
  simp only [submatrix_apply]
  have hj : Fin.castLE (Nat.le_of_lt_succ ((heights (rowLabel d n)) b).isLt) j = 0 := by
    apply Fin.ext
    have h : (heights (rowLabel d n) b).val = 1 := rowHeight b
    have h' := j.isLt
    change j.val = 0
    omega
  rw [hj,firstFix]

theorem rowFlagFixed (n : ℕ) (U : Rotation d) :
    repAction (rowLabel d n) (firstFlag U) *ᵥ unitFlag (heights (rowLabel d n)) U =
      unitFlag (heights (rowLabel d n)) U := by
  rw [unitFlag,mulVec_smul,repAction,modelAction,modelFlag,← mulVec_mulVec,
    mulVec_mulVec (flagAmplitude _ U.val),flagResolution,← mulVec_mulVec,tensorActionOnFlag,
    rowAmplitude]

end
end TrimmedKeyl487
