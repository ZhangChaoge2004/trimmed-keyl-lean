import Papers.TrimmedKeyl487.QRDifferential

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))
variable {B : CMatrix (Fin d)} (U : FlagUnitary d)

theorem qrDensityVelocity (hb : B.IsHermitian) :
    HasDerivAt (fun s => keylDensity h (flagCurve hb U s))
      ((Fintype.card (ModelIndex h) : ℂ) • qrDirection h U hb) 0 :=
  (qrDirectionVelocity h U hb).const_smul (Fintype.card (ModelIndex h) : ℂ)

theorem qrDensityDifferential (hb : B.IsHermitian) :
    modelGen h B * keylDensity h U + keylDensity h U * modelGen h B =
      (2 * qrScalar h U B) • keylDensity h U +
        deriv (fun s => keylDensity h (flagCurve hb U s)) 0 := by
  rw [(qrDensityVelocity h U hb).deriv,qrDensityProjector,Matrix.mul_smul,
    Matrix.smul_mul,← smul_add,smul_comm (2 * qrScalar h U B)
      (Fintype.card (ModelIndex h):ℂ),← smul_add]
  exact congrArg (fun M : CMatrix (ModelIndex h) => (Fintype.card (ModelIndex h):ℂ) • M)
    (qrDifferential h U hb)

end
end TrimmedKeyl487
