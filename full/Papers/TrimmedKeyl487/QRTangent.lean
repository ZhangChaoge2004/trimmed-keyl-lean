import Papers.TrimmedKeyl487.QRProduct

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (B : CMatrix (Fin d)) (U : FlagUnitary d)

theorem qrTangentValue (hb : B.IsHermitian) :
    qrX B U = TKBounds.qrTangent (TKBounds.flagConjugate B U.val) :=
  TKBounds.qrTangentUnique (rotatedHerm hb U) (qrProductSplit B U)
    (qrSkewEntry B U) (fun _ _ h => qrRDUpper B U h) (qrRDReal B U)

theorem qrRDDiagonal (hb : B.IsHermitian) (i : Fin d) :
    qrRD B U i i = TKBounds.flagConjugate B U.val i i := by
  have he := congrArg (fun M : CMatrix (Fin d) => M i i) (qrProductSplit B U)
  simpa only [Matrix.add_apply,qrTangentValue B U hb,TKBounds.qrTangent,
    lt_irrefl,ite_false,zero_add] using he.symm

theorem qrFlagVelocity (hb : B.IsHermitian) :
    HasDerivAt (qrUPath B U) (U.val * TKBounds.qrTangent (TKBounds.flagConjugate B U.val)) 0 := by
  have hu : U.val * U.valᴴ = 1 := (Unitary.mem_iff.mp U.property).2
  rw [← qrTangentValue B U hb,qrX,← Matrix.mul_assoc,hu,Matrix.one_mul]
  exact qrUVelocity B U

theorem qrFlagAgreement (hb : B.IsHermitian) :
    deriv (qrUPath B U) 0 = deriv (fun s => (flagCurve hb U s).val) 0 := by
  rw [(qrFlagVelocity B U hb).deriv,(flagCurveVelocity hb U).deriv]

end
end TrimmedKeyl487
