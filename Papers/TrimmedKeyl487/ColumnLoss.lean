import Papers.TrimmedKeyl487.ColumnCount

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {d n h K : ℕ}

def loss (a : Diagram d n) (K : ℕ) := discarded (heights a) K

theorem lossRows (a : Diagram d n) (K : ℕ) :
    loss a K = ∑ i, min (rows a i) (rowAt (heights a) K) := by
  rw [loss,discardedRows _ (heightsSorted a),heightsRows]

theorem rowAtDiagram (a : Diagram d n) (hk : K < d) :
    rowAt (heights a) K = rows a ⟨K,hk⟩ :=
  congrFun (heightsRows a) ⟨K,hk⟩

theorem lossZero (a : Diagram d n) (hk : columnHeight (rows a) ≤ K) : loss a K = 0 := by
  have he : rowAt (heights a) K = 0 := by
    by_cases hd : K < d
    · rw [rowAtDiagram a hd]
      exact Nat.eq_zero_of_not_pos (fun hm => not_lt.mpr hk ((columnPositive (rowsAntitone a) ⟨K,hd⟩).mpr hm))
    · exact rowAtPadding _ K (le_of_not_gt hd)
  simp [lossRows,he]

theorem lossDelete (a : Diagram d n) (hh : columnHeight (rows a) = h) (hk : K < h) :
    loss a K = h + loss (deleteColumn a hh) K := by
  have hd : K < d := hk.trans_le (hh ▸ columnDimension (rows a))
  have hv : 0 < rows a ⟨K,hd⟩ := (columnPositive (rowsAntitone a) ⟨K,hd⟩).mp (hh.symm ▸ hk)
  have hr : rows (deleteColumn a hh) = afterColumn (rows a) := rfl
  rw [lossRows,lossRows,rowAtDiagram _ hd,rowAtDiagram _ hd,hr]
  have he : h = ∑ i, if 0 < rows a i then 1 else 0 := by simp [← hh,columnHeight]
  rw [he,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold afterColumn; split <;> omega

end
end TrimmedKeyl487
