import Papers.TrimmedKeyl487.QRUpperVelocity
import Papers.TrimmedKeyl487.ReadCurve

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (B : CMatrix (Fin d)) (U : FlagUnitary d)

def qrX := U.valᴴ * qrUD B U

theorem qrSkew : star (qrX B U) = -qrX B U := by
  have hs : HasDerivAt (fun s => (qrUPath B U s)ᴴ) (qrUD B U)ᴴ 0 :=
    (starL' ℝ : CMatrix (Fin d) ≃L[ℝ] CMatrix (Fin d)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      0 (qrUVelocity B U)
  have hv := hs.mul (qrUVelocity B U)
  have he : (fun s => (qrUPath B U s)ᴴ) * qrUPath B U = fun _ => 1 :=
    funext fun s => (Unitary.mem_iff.mp (qrPathForm B U s).1).1
  rw [he,qrUPathZero] at hv
  have hf := hv.unique (hasDerivAt_const 0 (1:CMatrix (Fin d)))
  rw [qrX,Matrix.star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left hf

theorem qrSkewEntry (i j : Fin d) :
    qrX B U j i = -star (qrX B U i j) := by
  have he := congrArg (fun M : CMatrix (Fin d) => M j i) (qrSkew B U)
  change star (qrX B U i j) = -qrX B U j i at he
  rw [he,neg_neg]

end
end TrimmedKeyl487
