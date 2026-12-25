import Papers.TrimmedKeyl487.RoundBound

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

def flagMesh (d K n : ℕ) (ε : ℝ) := n*ε/(4*((n:ℝ)+donationBudget d K))

theorem flagMeshPos (d K : ℕ) (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    0 < flagMesh d K n ε := by
  have := donationBudgetNonneg d K
  unfold flagMesh
  positivity

theorem flagMeshError (d K : ℕ) (hn : 0 < n) (ε : ℝ) :
    2*flagMesh d K n ε*(1+donationBudget d K/n) = ε/2 := by
  have hn' : (0:ℝ) < n := by positivity
  have hb := add_pos_of_pos_of_nonneg hn' (donationBudgetNonneg d K)
  unfold flagMesh
  field_simp
  ring

end
end TrimmedKeyl487
