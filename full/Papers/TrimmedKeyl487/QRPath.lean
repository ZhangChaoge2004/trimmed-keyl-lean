import Papers.TrimmedKeyl487.QRGlobal
import Papers.TrimmedKeyl487.FlagCurve

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (B : CMatrix (Fin d)) (U : FlagUnitary d)

def qrUPath (s : ℝ) := (qrFlow B (s,U.val)).1

def qrRPath (s : ℝ) := (qrFlow B (s,U.val)).2

theorem qrPathForm (s : ℝ) :
    qrForm (exp (s • B) * U.val) (qrUPath B U s) (qrRPath B U s) :=
  (qrGlobal B s U.property).2.1

theorem qrUPathZero : qrUPath B U 0 = U.val :=
  congrArg Prod.fst (qrFlowZero B U.property)

theorem qrRPathZero : qrRPath B U 0 = 1 :=
  congrArg Prod.snd (qrFlowZero B U.property)

theorem qrPathSmooth :
    ContDiff ℝ ∞ (qrUPath B U) ∧ ContDiff ℝ ∞ (qrRPath B U) := by
  have he : ContDiff ℝ ∞ (fun s => qrFlow B (s,U.val)) := by
    refine contDiff_iff_contDiffAt.mpr fun s => ?_
    exact (qrGlobal B s U.property).2.2.2.comp s (contDiffAt_id.prodMk contDiffAt_const)
  exact ⟨he.fst,he.snd⟩

end
end TrimmedKeyl487
