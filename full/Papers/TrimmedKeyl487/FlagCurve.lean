import Papers.TrimmedKeyl487.FlagExtension

open QIT Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B : CMatrix (Fin d)}

theorem rotationSkew (hb : B.IsHermitian) (U : FlagUnitary d) :
    star (TKBounds.qrTangent (TKBounds.flagConjugate B U.val)) =
      -TKBounds.qrTangent (TKBounds.flagConjugate B U.val) := by
  let H := TKBounds.flagConjugate B U.val
  have hh : H.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [H,TKBounds.flagConjugate,Matrix.star_eq_conjTranspose,conjTranspose_mul,
      conjTranspose_conjTranspose,hb.eq,Matrix.mul_assoc]
  ext i j
  change star (TKBounds.qrTangent H j i) = -TKBounds.qrTangent H i j
  rcases lt_trichotomy i j with hl|hl|hl
  · simp [TKBounds.qrTangent,hl,hl.asymm,hh.apply]
  · subst j; simp [TKBounds.qrTangent]
  · simp [TKBounds.qrTangent,hl,hl.asymm,hh.apply]

def flagCurve (hb : B.IsHermitian) (U : FlagUnitary d) (s : ℝ) :=
  U * TKBounds.flagRotation _ (rotationSkew hb U) s

theorem flagCurveZero (hb : B.IsHermitian) (U : FlagUnitary d) :
    flagCurve hb U 0 = U := by
  have he : TKBounds.flagRotation _ (rotationSkew hb U) 0 = 1 := by
    apply Subtype.ext
    simp [TKBounds.flagRotation]
  rw [flagCurve,he,mul_one]

theorem flagCurveVelocity (hb : B.IsHermitian) (U : FlagUnitary d) :
    HasDerivAt (fun s => (flagCurve hb U s).val)
      (U.val * TKBounds.qrTangent (TKBounds.flagConjugate B U.val)) 0 := by
  have he := TKBounds.rightRotationDerivative _ (rotationSkew hb U) U 0
  rw [show U * TKBounds.flagRotation _ (rotationSkew hb U) 0 = U from flagCurveZero hb U] at he
  exact he

end
end TrimmedKeyl487
