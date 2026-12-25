import Papers.TrimmedKeyl487.QRField

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (B : CMatrix (Fin d)) (U : FlagUnitary d)

def qrFlag (s : ℝ) : FlagUnitary d := ⟨qrUPath B U s,(qrPathForm B U s).1⟩

theorem qrFlagZero : qrFlag B U 0 = U := Subtype.ext (qrUPathZero B U)

theorem qrFlagProduct (s : ℝ) :
    (qrFlag B U s).val * qrRPath B U s = exp (s • B) * U.val :=
  (qrPathForm B U s).2.2.2

theorem qrFlagUnique (s : ℝ) (V : FlagUnitary d) (R : CMatrix (Fin d))
    (ht : R.IsUpperTriangular) (hp : qrPositive R) (he : V.val * R = exp (s • B) * U.val) :
    V = qrFlag B U s ∧ R = qrRPath B U s := by
  have hf := qrUnique (show qrForm _ V.val R from ⟨V.property,ht,hp,he⟩) (qrPathForm B U s)
  exact ⟨Subtype.ext hf.1,hf.2⟩

end
end TrimmedKeyl487
