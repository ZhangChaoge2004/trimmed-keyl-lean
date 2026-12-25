import Papers.TrimmedKeyl487.QRTangent

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (B : CMatrix (Fin d)) (U : FlagUnitary d)

def qrTangentLinear (d : ℕ) : CMatrix (Fin d) →L[ℝ] CMatrix (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := TKBounds.qrTangent
      map_add' := by
        intro M N
        ext i j
        simp only [TKBounds.qrTangent,Matrix.add_apply]
        split_ifs <;> simp [add_comm]
      map_smul' := by
        intro c M
        ext i j
        simp only [TKBounds.qrTangent,Matrix.smul_apply,RingHom.id_apply]
        split_ifs <;> simp }

theorem qrTangentSmooth :
    ContDiff ℝ ∞ (fun M => TKBounds.qrTangent (TKBounds.flagConjugate B M)) :=
  (qrTangentLinear d).contDiff.comp
    ((((starL' ℝ : CMatrix (Fin d) ≃L[ℝ] CMatrix (Fin d)).contDiff).mul contDiff_const).mul
      contDiff_id)

theorem qrFieldSmooth :
    ContDiff ℝ ∞ (fun M => M * TKBounds.qrTangent (TKBounds.flagConjugate B M)) :=
  contDiff_id.mul (qrTangentSmooth B)

end
end TrimmedKeyl487
