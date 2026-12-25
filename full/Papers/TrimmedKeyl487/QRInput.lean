import Papers.TrimmedKeyl487.QRSmooth
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.FDeriv.Analytic

open QIT Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}
open NormedSpace

local instance qrRealAlgebra {m : ℕ} : NormedAlgebra ℝ (CMatrix (Fin m)) :=
  .restrictScalars ℝ ℂ (CMatrix (Fin m))

def qrInput (B : CMatrix (Fin d)) (p : ℝ × CMatrix (Fin d)) :=
  exp (p.1 • B) * p.2

theorem qrInputUnit (B : CMatrix (Fin d)) (s : ℝ) (hu : A ∈ unitary (CMatrix (Fin d))) :
    IsUnit (qrInput B (s,A)) :=
  (Matrix.isUnit_exp _).mul ((Matrix.isUnit_iff_isUnit_det A).mpr
    (Matrix.isUnit_det_of_left_inverse (Unitary.mem_iff.mp hu).1))

theorem qrInputSmooth (B : CMatrix (Fin d)) : ContDiff ℝ ∞ (qrInput B) := by
  have he : ContDiff ℝ ∞ (exp : CMatrix (Fin d) → CMatrix (Fin d)) :=
    contDiff_iff_contDiffAt.mpr fun X => (exp_analytic (𝕂:=ℝ) X).contDiffAt
  exact (he.comp (contDiff_fst.smul contDiff_const)).mul contDiff_snd

end
end TrimmedKeyl487
