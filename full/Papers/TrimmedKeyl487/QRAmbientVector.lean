import Papers.TrimmedKeyl487.QRLeftDerivative

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))
variable {B : CMatrix (Fin d)} (U : FlagUnitary d)

def qrAmbientVector (M : CMatrix (Fin d)) := unitScale h • modelFlag h M

theorem qrAmbientVectorSmooth (i : ModelIndex h) :
    ContDiff ℝ 1 (fun M => qrAmbientVector h M i) := by
  change ContDiff ℝ 1 (fun M : CMatrix (Fin d) =>
    unitScale h * ∑ I, (modelBasis h)ᴴ i I * flagAmplitude h M I)
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro I _
  exact contDiff_const.mul (TKBounds.flagAmplitudeSmooth h I)

def qrMatrixOf (ι : Type) [Fintype ι] : (ι → ι → ℂ) →L[ℝ] CMatrix ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M i j => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end
end TrimmedKeyl487
