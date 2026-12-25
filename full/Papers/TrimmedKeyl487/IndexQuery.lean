import Papers.TrimmedKeyl487.CodeQuery
import Papers.TrimmedKeyl487.PolarTest
import QIT.Coding.Quantum.PolyApprox.TensorNorm

open Matrix QIT
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {m s H : ℕ} {F : ℝ}

def codeQuery (x : SignWord m s) : CMatrix (Fin (s+m)) :=
  (codeBlock x).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem codeQueryProperties (hm : 0 < m) (x : SignWord m s) :
    (codeQuery x).IsHermitian ∧ (codeQuery x).trace = 0 ∧
    ‖codeQuery x‖ = ‖signMat x‖/10 ∧
    (codeQuery x * codeQuery x).trace = ((2*(s:ℝ)/100:ℝ):ℂ) := by
  obtain ⟨ha,ht,hn,hf⟩ := codeBlockProperties hm x
  unfold codeQuery
  refine ⟨ha.submatrix _,(permutedTrace _ _).trans ht,?_,?_⟩
  · exact (QuantumPolyApprox.matrix_reindex_norm finSumFinEquiv (codeBlock x)).trans hn
  · rw [submatrix_mul_equiv,permutedTrace,hf]

theorem bookQueries (C : MatrixBook m s H) (hm : 0 < m) (hf : (s:ℝ) ≤ F) (i : Fin H) :
    (codeQuery (C.word i)).IsHermitian ∧ ‖codeQuery (C.word i)‖ ≤ 1 ∧
    (codeQuery (C.word i)).trace = 0 ∧
    (codeQuery (C.word i) * codeQuery (C.word i)).trace.re ≤ F := by
  obtain ⟨ha,ht,hn,h2⟩ := codeQueryProperties hm (C.word i)
  refine ⟨ha,?_,ht,?_⟩
  · rw [hn]; linarith [C.bounded i]
  · rw [h2,Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) s]

end
end TrimmedKeyl487
