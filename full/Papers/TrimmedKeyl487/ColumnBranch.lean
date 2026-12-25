import Papers.TrimmedKeyl487.EmptyAtom

open QIT Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d]

def singleColumnLabel (n : ℕ) : Diagram n n :=
  ⟨fun _ => 1,fun _ _ _ => le_rfl,by simp⟩

theorem columnBranch (hk : cutoff n n < n) :
    ∑ i, (shortCols (heights (singleColumnLabel n)) (cutoff n n) i).val = 0 := by
  have he (i : Fin n) : rowAt (heights (singleColumnLabel n)) i.val = 1 := by
    change rowSize (heights (singleColumnLabel n)) i = _
    rw [heightsRows]
    rfl
  rw [← boxesByRows]
  apply Finset.sum_eq_zero
  intro i _
  change rowAt (shortCols _ _) i.val = _
  rw [shortRow _ (heightsSorted _),he i,he ⟨_,hk⟩,Nat.sub_self]

theorem columnCutoff (hn : 144 < n) : cutoff n n < n := by
  have hx : (144:ℝ) < n := by exact_mod_cast hn
  have hs : (12:ℝ) < Real.sqrt n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n),Real.sqrt_nonneg (n:ℝ)]
  have ht := mul_lt_mul_of_pos_right hs (by linarith : 0 < Real.sqrt n)
  rw [← sq,Real.sq_sqrt (Nat.cast_nonneg n)] at ht
  exact_mod_cast (cutoffFactor n (show 0 < n by omega)).trans_lt ht

end
end TrimmedKeyl487
