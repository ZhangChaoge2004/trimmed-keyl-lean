import Papers.TrimmedKeyl487.LastDonation
import Papers.TrimmedKeyl487.RowRecordLaw

open QIT Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d]

theorem rowShortCount (d : ℕ) [NeZero d] (hn : 0 < n) :
    rowCount (shortCols (heights (rowLabel d n)) (cutoff d n)) = 1 := by
  have hk := (cutoffBounds (Nat.pos_of_ne_zero (NeZero.ne d)) hn).1
  have he (i : Fin d) :
      rowSize (shortCols (heights (rowLabel d n)) (cutoff d n)) i =
        if i = 0 then n else 0 := by
    change rowAt (shortCols _ _) i.val = _
    rw [shortRow _ (heightsSorted _),(rowCut _ hk).1,Nat.sub_zero]
    change rowSize (heights (rowLabel d n)) i = _
    rw [heightsRows,rowLabelSize]
  rw [rowCount]
  have hf (i : Fin d) : (0 < if i = 0 then n else 0) ↔ i = 0 := by
    by_cases hi : i = 0 <;> simp [hi,hn]
  have hh : Finset.univ.filter (fun i : Fin d =>
      0 < rowSize (shortCols (heights (rowLabel d n)) (cutoff d n)) i) = {0} := by
    ext i
    simp [he,hf]
  rw [hh,Finset.card_singleton]

theorem rowLastDonation (hd : 1 < d) (hn : 0 < n) (i : Fin d) (hi : i.val+1 = d) :
    donationReal (shortCols (heights (rowLabel d n)) (cutoff d n)) i = -1 := by
  have he := (lastDonation (shortCols (heights (rowLabel d n)) (cutoff d n)) i hi).1
  rw [rowShortCount d hn,Nat.cast_one] at he
  exact he hd

end
end TrimmedKeyl487
