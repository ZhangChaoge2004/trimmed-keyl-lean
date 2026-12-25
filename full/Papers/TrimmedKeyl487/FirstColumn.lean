import Papers.TrimmedKeyl487.FirstFlag
import Papers.TrimmedKeyl487.IdleTrim

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} [NeZero d]

def firstColumn (U : Rotation d) : Fin d → ℂ := U.val.col 0

theorem firstColumnLength (U : Rotation d) : star (firstColumn U) ⬝ᵥ firstColumn U = 1 := by
  have h : U.valᴴ * U.val = 1 := U.property.1
  exact (congrFun (congrFun h 0) 0).trans (one_apply_eq (α:=ℂ) _)

theorem firstOuter (U : Rotation d) :
    firstFlag U = vecMulVec (firstColumn U) (star (firstColumn U)) := by
  ext i j
  exact firstFlagEntry U i j

theorem firstFix (U : Rotation d) (i : Fin d) :
    (firstFlag U * U.val) i 0 = U.val i 0 := by
  have h : firstFlag U *ᵥ firstColumn U = firstColumn U := by
    rw [firstOuter,vecMulVec_mulVec,firstColumnLength,MulOpposite.op_one,one_smul]
  exact congrFun h i

end
end TrimmedKeyl487
