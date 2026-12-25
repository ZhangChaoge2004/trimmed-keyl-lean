import Papers.TrimmedKeyl487.QROuter

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))

theorem qrConjugation {B : CMatrix (Fin d)} (hb : B.IsHermitian)
    (U : FlagUnitary d) (s : ℝ) :
    exp (s • modelGen h B) * qrProjector h U * exp (s • modelGen h B) =
      (∏ i, qrRPath B U s i i ^ (2 * rowSize h i)) • qrProjector h (qrFlag B U s) := by
  have he : star (unitFlag h U) ᵥ* exp (s • modelGen h B) =
      star (exp (s • modelGen h B) *ᵥ unitFlag h U) := by
    rw [star_mulVec,qrExponentialStar h hb]
  rw [qrProjector,qrProjector,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,he,qrFlagAction,
    qrOuterScale _ _ (qrCharacterStar h (qrPathForm B U s).2.2.1),qrCharacterDouble]

end
end TrimmedKeyl487
