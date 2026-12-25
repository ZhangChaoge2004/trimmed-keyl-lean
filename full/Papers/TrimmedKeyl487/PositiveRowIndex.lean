import Papers.TrimmedKeyl487.DonationGap
import Papers.TrimmedKeyl487.Shape

open TKBounds
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem positiveRowIndex (i : Fin d) :
    i.val < rowCount h ↔ 0 < rowsOfColumns h i :=
  initialCount (fun j => 0 < rowsOfColumns h j)
    (fun _ _ hij hj => lt_of_lt_of_le hj (TKBounds.rowsAntitone h hij)) i

theorem endpointLast (i : Fin d) (hi : i.val+1=d) :
    (lastEqualRow (rowsOfColumns h) i).val+1=d := by
  have := (endpointContains h i).2
  omega

theorem endpointZeroStart (i : Fin d) (hi : rowsOfColumns h i = 0) :
    (firstEqualRow (rowsOfColumns h) i).val = rowCount h := by
  have hb := (endpointRows h i).1.trans hi
  have hc : rowCount h ≤ (firstEqualRow (rowsOfColumns h) i).val :=
    not_lt.mp (fun he => ((positiveRowIndex h _).mp he).ne' hb)
  let j : Fin d := ⟨rowCount h,lt_of_le_of_lt hc (firstEqualRow (rowsOfColumns h) i).isLt⟩
  have hz : rowsOfColumns h j = 0 :=
    Nat.eq_zero_of_not_pos fun hp => (lt_irrefl (rowCount h)) ((positiveRowIndex h j).mpr hp)
  have hm : j ∈ flagRowClass (rowsOfColumns h) i := by simp [flagRowClass,hz,hi]
  rw [rowClassInterval _ (TKBounds.rowsAntitone h)] at hm
  exact le_antisymm (Finset.mem_Icc.mp hm).1 hc

end
end TrimmedKeyl487
