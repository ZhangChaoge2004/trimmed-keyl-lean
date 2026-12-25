import Papers.TrimmedKeyl487.PauliLetter
import QIT.Core.POVMProbability

open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {n M N : ℕ}

def outcomeSign (b : Bool) : ℝ := if b then -1 else 1

theorem outcomeAbs (b : Bool) : |outcomeSign b| = 1 := by cases b <;> simp [outcomeSign]

def pauliBin (a : Fin 4) (b : Bool) : CMatrix (Fin 2) :=
  (2:ℂ)⁻¹ • (1 + (outcomeSign b : ℂ) • pauliLetter a)

theorem pauliBinHerm (a : Fin 4) (b : Bool) : (pauliBin a b)ᴴ = pauliBin a b := by
  simp [pauliBin,(pauliHerm _).eq]

theorem pauliBinSquare (a : Fin 4) (b : Bool) : pauliBin a b * pauliBin a b = pauliBin a b := by
  cases b <;>
    simp [pauliBin,outcomeSign,Matrix.add_mul,Matrix.mul_add,
      pauliSquared] <;> module

def pauliBinPOVM (a : Fin 4) : POVM Bool (Fin 2) where
  effects := pauliBin a
  pos b := by
    have h := posSemidef_conjTranspose_mul_self (pauliBin a b)
    rwa [pauliBinHerm,pauliBinSquare] at h
  sum_eq_one := by simp [pauliBin,outcomeSign]; module

theorem pauliBinRead (a : Fin 4) :
    ∑ b, (outcomeSign b : ℂ) • pauliBin a b = pauliLetter a := by
  simp [pauliBin,outcomeSign]
  module

end
end TrimmedKeyl487
