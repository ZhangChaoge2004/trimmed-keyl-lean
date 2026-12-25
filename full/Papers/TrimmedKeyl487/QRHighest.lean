import Papers.TrimmedKeyl487.QRExtension

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))

theorem qrHighestAmplitude {R : CMatrix (Fin d)} (ht : R.IsUpperTriangular) :
    flagAmplitude h R = qrCharacter h R • flagAmplitude h 1 := by
  funext I
  have he := triangularFlagAmplitude h 1 R ht I
  rw [Matrix.one_mul] at he
  exact he.trans (mul_comm _ _)

theorem qrHighest {R : CMatrix (Fin d)} (ht : R.IsUpperTriangular) :
    modelAction h R *ᵥ unitFlag h 1 = qrCharacter h R • unitFlag h 1 := by
  change modelAction h R *ᵥ (unitScale h • modelFlag h 1) =
    qrCharacter h R • (unitScale h • modelFlag h 1)
  rw [mulVec_smul,modelAction,modelFlag,← mulVec_mulVec,mulVec_mulVec (flagAmplitude h 1),
    flagResolution,← mulVec_mulVec,tensorActionOnFlag,Matrix.mul_one,qrHighestAmplitude h ht,
    mulVec_smul,smul_comm (unitScale h)]

end
end TrimmedKeyl487
