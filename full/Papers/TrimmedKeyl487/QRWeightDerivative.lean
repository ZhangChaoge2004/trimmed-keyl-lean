import Papers.TrimmedKeyl487.QRWeight

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))
variable {B : CMatrix (Fin d)} (U : FlagUnitary d)

theorem qrWeightDerivative (hb : B.IsHermitian) :
    HasDerivAt (qrWeight h U B) (2 * qrScalar h U B) 0 := by
  have he := TKBounds.highestCharacterDerivative (fun i => 2 * rowSize h i)
    (fun i s => qrRPath B U s i i) (fun i => TKBounds.flagConjugate B U.val i i)
    (fun i => by rw [qrRPathZero,one_apply_eq]) (qrDiagonalDerivative U hb)
  apply he.congr_deriv
  rw [qrScalar,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

end
end TrimmedKeyl487
