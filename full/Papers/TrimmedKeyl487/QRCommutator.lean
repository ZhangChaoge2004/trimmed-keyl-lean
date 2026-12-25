import Papers.TrimmedKeyl487.QRPlanes

open QIT Matrix NormedSpace
open TKBounds (planeReal planeImag flagConjugate rightFlagDerivative realCoefficient imagCoefficient)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B : CMatrix (Fin d)} (U : FlagUnitary d)

theorem qrRotationVelocity {Y : CMatrix (Fin d)} (hy : star Y = -Y) :
    HasDerivAt (fun s => (U * TKBounds.flagRotation Y hy s).val) (U.val * Y) 0 := by
  simpa only [show TKBounds.flagRotation Y hy 0 = 1 by
    apply Subtype.ext; simp [TKBounds.flagRotation],mul_one] using
    TKBounds.rightRotationDerivative Y hy U 0

theorem qrConjugateVelocity (B : CMatrix (Fin d)) {Y : CMatrix (Fin d)} (hy : star Y = -Y) :
    HasDerivAt (fun s => flagConjugate B (U * TKBounds.flagRotation Y hy s).val)
      (flagConjugate B U.val * Y - Y * flagConjugate B U.val) 0 := by
  let f := fun s => (U * TKBounds.flagRotation Y hy s).val
  have hz : f 0 = U.val := by simp [f,TKBounds.flagRotation]
  have he : HasDerivAt f (U.val * Y) 0 := qrRotationVelocity U hy
  have hs : HasDerivAt (fun s => star (f s)) (star (U.val * Y)) 0 :=
    (starL' ℝ : CMatrix (Fin d) ≃L[ℝ] CMatrix (Fin d)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      0 he
  have hf := (hs.mul_const B).mul he
  apply hf.congr_deriv
  simp only [hz,star_mul,hy,neg_mul,Matrix.mul_assoc,flagConjugate,sub_eq_add_neg,add_comm]

end
end TrimmedKeyl487
