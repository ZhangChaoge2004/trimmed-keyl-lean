import Papers.TrimmedKeyl487.QRProjectorVelocity

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))
variable {B : CMatrix (Fin d)} (U : FlagUnitary d)

theorem qrRightDerivative (hb : B.IsHermitian) :
    HasDerivAt (fun s => qrWeight h U B s • qrProjector h (qrFlag B U s))
      ((2 * qrScalar h U B) • qrProjector h U + qrDirection h U hb) 0 := by
  have he := (qrWeightDerivative h U hb).smul (qrProjectorVelocity h U hb)
  apply he.congr_deriv
  rw [qrFlagZero,qrWeightZero,one_smul]
  exact add_comm _ _

end
end TrimmedKeyl487
