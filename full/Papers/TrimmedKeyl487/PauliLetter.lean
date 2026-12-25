import Papers.TrimmedKeyl487.FactorMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.CStarAlgebra.Matrix

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {n s t : ℕ}

def pauliLetter : Fin 4 → CMatrix (Fin 2)
  | 0 => 1
  | 1 => !![0,1;1,0]
  | 2 => !![0,-Complex.I;Complex.I,0]
  | 3 => !![1,0;0,-1]

theorem pauliHerm (a : Fin 4) : (pauliLetter a).IsHermitian := by
  rw [IsHermitian]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliLetter]

theorem pauliSquared (a : Fin 4) : pauliLetter a * pauliLetter a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliLetter,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,Complex.I_mul_I]

theorem pauliLetterTrace (a : Fin 4) : (pauliLetter a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;> norm_num [pauliLetter,Matrix.trace,Fin.sum_univ_two,Matrix.one_apply]

end
end TrimmedKeyl487
