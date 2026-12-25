import Papers.TrimmedKeyl487.FigureColumns

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (hd : 5 ≤ d)

theorem figureSplit :
    let h := figureColumns hd
    rowAt h 2 = 2 ∧ discarded h 2 = 9 ∧
    (∑ i, (shortCols h 2 i).val) = 3 ∧
    (fun i : Fin 5 => rowAt (shortCols h 2) i.val) = ![2,1,0,0,0] ∧
    (fun i : Fin 5 => rowAt (longCols h 2) i.val) = ![2,2,2,2,1] := by
  have ha : rowAt (figureColumns hd) 2 = 2 := congrFun (figureRows hd) 2
  have hj : discarded (figureColumns hd) 2 = 9 := by
    change (∑ i : Fin (rowAt (figureColumns hd) 2),
      (![5,4,2,1] : Fin 4 → ℕ) (Fin.castLE (rowAtBound (figureColumns hd) 2) i)) = 9
    generalize_proofs h
    revert h
    rw [ha]
    intro h
    rfl
  have hs := trimmedSize _ (figureColumnsSorted hd) 2
  rw [figureSize,hj] at hs
  refine ⟨ha,hj,Nat.add_right_cancel (hs.symm.trans (show 12 = 3+9 by rfl)),?_,?_⟩
  · funext i
    rw [shortRow _ (figureColumnsSorted hd),ha,congrFun (figureRows hd) i]
    revert i
    decide
  · funext i
    rw [longRow _ (figureColumnsSorted hd),ha,congrFun (figureRows hd) i]
    revert i
    decide

end
end TrimmedKeyl487
