import Papers.TrimmedKeyl487.QRDivergence

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}

theorem qrFixedDerivative (hy : star Y = -Y) (U : FlagUnitary d)
    {f : CMatrix (Fin d) → ℂ} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun s => f (U * flagRotation Y hy s).val)
      (rightFlagDerivative f Y U.val) 0 :=
  HasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hf.differentiable (by norm_num)).differentiableAt (x:=U.val)).hasFDerivAt
    (qrRotationVelocity U hy) (by simp [flagRotation])

theorem qrWeightVelocity (hb : B.IsHermitian) {g : FlagUnitary d → ℂ} (hg : flagRegular g)
    (U : FlagUnitary d) :
    HasDerivAt (fun s => g (flagCurve hb U s)) (flagCurveDerivative hb g U) 0 := by
  obtain ⟨f,hf,he⟩ := flagExtension hg
  rw [← extensionFree hb g hf he]
  exact extensionDerivative hb g hf he U

end
end TrimmedKeyl487
