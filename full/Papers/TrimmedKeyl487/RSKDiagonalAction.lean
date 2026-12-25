import Papers.TrimmedKeyl487.RSKTraceBound
import Papers.TrimmedKeyl487.AlternatingTrace

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskDiagonalAction (h : Fin n → Fin (d+1)) (p : Fin d → ℝ) :
    flagTensorAction h (diagState p) =
      diagonal (fun I : FlagIndices h => ((∏ b, ∏ j, p (I b j) : ℝ) : ℂ)) := by
  ext I J
  rw [flagTensorAction,diagonal_apply]
  split
  · subst J
    simp [diagState]
  · next he =>
    obtain ⟨b,hb⟩ := Function.ne_iff.mp he
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
    exact Finset.prod_eq_zero (Finset.mem_univ b)
      (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [diagState,hj]))

end TrimmedKeyl487
