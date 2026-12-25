import Papers.TrimmedKeyl487.RSKFlagIndependent
import Papers.TrimmedKeyl487.Cartan

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

noncomputable def rskSelectRows (a : Diagram d n) : Matrix (RSKImage a) (RepIndex a) ℂ :=
  (modelBasis (heights a)).submatrix rskFlagIndex id

theorem rskSelectApply (a : Diagram d n) (X : CMatrix (Fin d)) :
    rskSelectRows a *ᵥ modelFlag (heights a) X =
      fun t => flagAmplitude (heights a) X (rskFlagIndex t) := by
  have h := flagResolution (heights a) X
  rw [← mulVec_mulVec] at h
  funext t
  exact congrFun h (rskFlagIndex t)

end TrimmedKeyl487
