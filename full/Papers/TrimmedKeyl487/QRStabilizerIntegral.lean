import Papers.TrimmedKeyl487.QRStabilizerMean

open QIT Matrix MeasureTheory NormedSpace
open TKBounds (flagConjugate rightFlagDerivative flagHaar flagRotation)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B Y : CMatrix (Fin d)}
variable {k : ℕ} (h : Fin k → Fin (d+1))
attribute [local instance] stabilizerMeas stabilizerCompact stabilizerBorel stabilizerProb
  stabilizerHaarMeasure stabilizerRight
variable [NeZero d]

theorem qrStabilizerIntegral {f : FlagUnitary d → ℂ} (hf : Continuous f) :
    (∫ U, ∫ W : rowStabilizer h, f (U * W.val) ∂stabilizerHaar h ∂flagHaar d) =
    ∫ U, f U ∂flagHaar d := by
  let _ : (flagHaar d).IsMulRightInvariant := TKBounds.flagHaarRight d
  have hc : Continuous (Function.uncurry (fun (U : FlagUnitary d) (W : rowStabilizer h) =>
      f (U * W.val))) :=
    hf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  rw [integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)]
  simp only [integral_mul_right_eq_self,integral_const,probReal_univ,one_smul]

end
end TrimmedKeyl487
