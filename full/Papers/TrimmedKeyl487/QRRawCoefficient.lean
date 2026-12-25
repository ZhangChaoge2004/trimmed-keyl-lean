import Papers.TrimmedKeyl487.QRDensityParts

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))

theorem qrRawCoefficient (hb : B.IsHermitian) (U : FlagUnitary d) :
    2 * qrScalar h U B - qrDivergence B U = 2 * TKBounds.rawFlagRead h B U.val := by
  have hd (i : Fin d) : ((flagConjugate B U.val i i).re:ℂ) = flagConjugate B U.val i i :=
    Complex.conj_eq_iff_re.mp (rotatedHerm hb U i i).symm
  simp only [qrDivergenceStaircase U hb,qrScalar,TKBounds.rawFlagRead,hd,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold rowSize TKBounds.rowsOfColumns
  ring

end
end TrimmedKeyl487
