import Papers.TrimmedKeyl487.QRConjugation

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))
variable {B : CMatrix (Fin d)} (U : FlagUnitary d)

def qrWeight (B : CMatrix (Fin d)) (s : ℝ) :=
  ∏ i, qrRPath B U s i i ^ (2 * rowSize h i)

def qrScalar (B : CMatrix (Fin d)) :=
  ∑ i, (rowSize h i : ℂ) * TKBounds.flagConjugate B U.val i i

theorem qrWeightZero (B : CMatrix (Fin d)) : qrWeight h U B 0 = 1 := by
  simp [qrWeight,qrRPathZero]

theorem qrDiagonalDerivative (hb : B.IsHermitian) (i : Fin d) :
    HasDerivAt (fun s => qrRPath B U s i i) (TKBounds.flagConjugate B U.val i i) 0 := by
  rw [← qrRDDiagonal B U hb i]
  exact qrRVelocityEntry B U i i

end
end TrimmedKeyl487
