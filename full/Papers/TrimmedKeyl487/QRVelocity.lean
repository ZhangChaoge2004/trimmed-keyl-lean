import Papers.TrimmedKeyl487.QRPath

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (B : CMatrix (Fin d)) (U : FlagUnitary d)

def qrUD := deriv (qrUPath B U) 0
def qrRD := deriv (qrRPath B U) 0

theorem qrUVelocity : HasDerivAt (qrUPath B U) (qrUD B U) 0 :=
  ((qrPathSmooth B U).1.differentiable (by simp) 0).hasDerivAt

theorem qrRVelocity : HasDerivAt (qrRPath B U) (qrRD B U) 0 :=
  ((qrPathSmooth B U).2.differentiable (by simp) 0).hasDerivAt

theorem qrRVelocityEntry (i j : Fin d) :
    HasDerivAt (fun s => qrRPath B U s i j) (qrRD B U i j) 0 :=
  (TKBounds.flagEntryCLM i j).hasFDerivAt.comp_hasDerivAt 0 (qrRVelocity B U)

end
end TrimmedKeyl487
