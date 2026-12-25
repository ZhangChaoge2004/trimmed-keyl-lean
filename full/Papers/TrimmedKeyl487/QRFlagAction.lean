import Papers.TrimmedKeyl487.QRHighest

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))

theorem qrFlagAction (B : CMatrix (Fin d)) (U : FlagUnitary d) (s : ℝ) :
    exp (s • modelGen h B) *ᵥ unitFlag h U =
      qrCharacter h (qrRPath B U s) • unitFlag h (qrFlag B U s) := by
  rw [← modelExp,← unitFlagAction h U,mulVec_mulVec,← modelMul,← qrFlagProduct,
    modelMul,← mulVec_mulVec,qrHighest h (qrPathForm B U s).2.1,mulVec_smul,unitFlagAction]

end
end TrimmedKeyl487
