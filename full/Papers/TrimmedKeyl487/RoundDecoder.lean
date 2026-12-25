import Papers.TrimmedKeyl487.RoundMesh
import Papers.TrimmedKeyl487.UpperAssembly

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem roundDecoder (hn : 0 < n) (z : Outcome d n) (V : FlagUnitary d)
    {ε : ℝ} (hx : ‖z.2.val-V.val‖ ≤ flagMesh d (cutoff d n) n ε) :
    traceNorm (decoder z - decoder (z.1,V)) ≤ ε/2 ∧
    ∀ A : CMatrix (Fin d), ‖A‖ ≤ 1 →
      ‖(decoder z*A).trace - (decoder (z.1,V)*A).trace‖ ≤ ε/2 := by
  have hb : traceNorm (decoder z - decoder (z.1,V)) ≤ ε/2 :=
    (roundBound (heights z.1) (heightsSorted _) (heightsSum _) hn (cutoff d n) z.2 V hx).trans_eq
      (flagMeshError d (cutoff d n) hn ε)
  exact ⟨hb,fun _ ha => (roundExpectation _ _ ha).trans hb⟩

end
end TrimmedKeyl487
