import Papers.TrimmedKeyl487.QRInput

open QIT Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}

def qrFlow (B : CMatrix (Fin d)) (p : ℝ × CMatrix (Fin d)) :=
  (qrQ (qrInput B p),qrR (qrInput B p))

theorem qrGlobal (B : CMatrix (Fin d)) (s : ℝ) (hu : A ∈ unitary (CMatrix (Fin d))) :
    IsUnit (qrInput B (s,A)) ∧
    qrForm (qrInput B (s,A)) (qrFlow B (s,A)).1 (qrFlow B (s,A)).2 ∧
    (∀ Q R, qrForm (qrInput B (s,A)) Q R → (Q,R) = qrFlow B (s,A)) ∧
    ContDiffAt ℝ ∞ (qrFlow B) (s,A) := by
  have hi := qrInputUnit B s hu
  have hf := qrFactorization hi
  refine ⟨hi,hf,?_,(qrSmooth hi).comp (s,A) (qrInputSmooth B).contDiffAt⟩
  intro Q R hg
  exact Prod.ext (qrUnique hg hf).1 (qrUnique hg hf).2

theorem qrFlowZero (B : CMatrix (Fin d)) (hu : A ∈ unitary (CMatrix (Fin d))) :
    qrFlow B (0,A) = (A,1) := by
  have he : qrInput B (0,A) = A := by simp [qrInput]
  rw [qrFlow,he]
  exact Prod.ext (qrOnUnitary hu).1 (qrOnUnitary hu).2

end
end TrimmedKeyl487
