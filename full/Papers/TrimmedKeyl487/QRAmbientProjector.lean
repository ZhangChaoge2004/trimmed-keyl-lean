import Papers.TrimmedKeyl487.QRAmbientVector

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))
variable {B : CMatrix (Fin d)} (U : FlagUnitary d)

def qrAmbientProjector (M : CMatrix (Fin d)) :=
  vecMulVec (qrAmbientVector h M) (star (qrAmbientVector h M))

theorem qrProjectorSmooth : ContDiff ℝ 1 (qrAmbientProjector h) := by
  have he : ContDiff ℝ 1 (fun M : CMatrix (Fin d) => fun i j =>
      qrAmbientVector h M i * star (qrAmbientVector h M j)) := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    exact (qrAmbientVectorSmooth h i).mul (Complex.conjCLE.contDiff.comp
      (qrAmbientVectorSmooth h j))
  exact (qrMatrixOf (ModelIndex h)).contDiff.comp he

theorem qrProjectorExtension : qrAmbientProjector h U.val = qrProjector h U := rfl

end
end TrimmedKeyl487
