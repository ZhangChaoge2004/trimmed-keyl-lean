import Papers.TrimmedKeyl487.SplitUnitaryDerivative
import Papers.TrimmedKeyl487.CartanCharacter

open QIT QIT.TensorPower Matrix NormedSpace
open scoped Kronecker ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem cartanByDifferentiation (h : Fin k → Fin (d+1)) (K : ℕ)
    {B : CMatrix (Fin d)} (hb : B.IsHermitian) :
    splitSum (modelGen (shortCols h K) B) (modelGen (longCols h K) B) * cartan h K =
      cartan h K * modelGen h B := by
  exact derivativeIntertwine (cartan h K)
    (splitUnitaryDerivative (shortCols h K) (longCols h K) B) (unitaryGenerator h B)
    (fun s => (cartanRealizes h K).1 ⟨_,hermitianExponential hb s⟩)

end
end TrimmedKeyl487
