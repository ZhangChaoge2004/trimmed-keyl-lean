import Papers.TrimmedKeyl487.QRAmbientProjector

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))
variable {B : CMatrix (Fin d)} (U : FlagUnitary d)

def qrDirection (hb : B.IsHermitian) :=
  deriv (fun s => qrProjector h (flagCurve hb U s)) 0

theorem qrProjectorVelocity (hb : B.IsHermitian) :
    HasDerivAt (fun s => qrProjector h (qrFlag B U s)) (qrDirection h U hb) 0 := by
  have hf := ((qrProjectorSmooth h).differentiable (by norm_num)).differentiableAt (x:=U.val)
  have he := qrTestVelocity B U hb hf
  have hd : deriv (fun s => qrProjector h (qrFlag B U s)) 0 = qrDirection h U hb :=
    qrTestAgreement B U hb hf
  exact he.congr_deriv (he.deriv.symm.trans hd)

theorem qrDirectionVelocity (hb : B.IsHermitian) :
    HasDerivAt (fun s => qrProjector h (flagCurve hb U s)) (qrDirection h U hb) 0 := by
  have hf := ((qrProjectorSmooth h).differentiable (by norm_num)).differentiableAt (x:=U.val)
  have he := HasFDerivAt.comp_hasDerivAt_of_eq 0 hf.hasFDerivAt (flagCurveVelocity hb U)
    (congrArg Subtype.val (flagCurveZero hb U)).symm
  exact he.congr_deriv he.deriv.symm

end
end TrimmedKeyl487
