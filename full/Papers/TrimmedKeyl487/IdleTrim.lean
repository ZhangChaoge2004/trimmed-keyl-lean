import Papers.TrimmedKeyl487.CartanProjector
import Papers.TrimmedKeyl487.RowLabel

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k K : ℕ} {h : Fin k → Fin (d+1)}

theorem idleTrim (hz : rowAt h K = 0) (U : FlagUnitary d) :
    trimEffect h K U = keylDensity h U := by
  rw [trimEffect,keylDensity,keylDensity,shortDimension hz,cutEffect,smul_kronecker,
    Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg _ (cartanProjector hz U)

theorem rowUntrimmed [NeZero d] (n : ℕ) (hk : 1 ≤ K) (U : FlagUnitary d) :
    trimEffect (heights (rowLabel d n)) K U = keylDensity (heights (rowLabel d n)) U :=
  idleTrim (rowCut K hk).1 U

end
end TrimmedKeyl487
