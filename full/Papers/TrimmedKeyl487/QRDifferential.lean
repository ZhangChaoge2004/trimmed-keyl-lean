import Papers.TrimmedKeyl487.QRRightDerivative

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))
variable {B : CMatrix (Fin d)} (U : FlagUnitary d)

theorem qrDifferential (hb : B.IsHermitian) :
    modelGen h B * qrProjector h U + qrProjector h U * modelGen h B =
      (2 * ∑ i, (rowSize h i:ℂ) * TKBounds.flagConjugate B U.val i i) • qrProjector h U +
        deriv (fun s => qrProjector h (flagCurve hb U s)) 0 := by
  have he := qrLeftDerivative h U B
  have hf : (fun s : ℝ =>
      exp (s • modelGen h B) * qrProjector h U * exp (s • modelGen h B)) =
      (fun s => qrWeight h U B s • qrProjector h (qrFlag B U s)) :=
    funext (qrConjugation h hb U)
  rw [hf] at he
  exact he.unique (qrRightDerivative h U hb)

end
end TrimmedKeyl487
