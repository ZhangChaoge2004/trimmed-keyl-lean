import Papers.TrimmedKeyl487.Shape

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (hd : 5 ≤ d)

def figureColumns (i : Fin 4) : Fin (d+1) :=
  ⟨(![5,4,2,1] : Fin 4 → ℕ) i, by
    have h : ∀ i : Fin 4, (![5,4,2,1] : Fin 4 → ℕ) i ≤ 5 := by decide
    exact Nat.lt_succ_of_le ((h i).trans hd)⟩

theorem figureColumnsSorted : Antitone (figureColumns hd) := by
  have he : ∀ i j : Fin 4, i ≤ j → (![5,4,2,1] : Fin 4 → ℕ) j ≤ ![5,4,2,1] i := by decide
  exact fun i j h => Fin.le_def.mpr (he i j h)

theorem figureSize : ∑ i, (figureColumns hd i).val = 12 := by
  change ∑ i, (![5,4,2,1] : Fin 4 → ℕ) i = 12
  decide

theorem figureRows :
    (fun i : Fin 5 => rowAt (figureColumns hd) i.val) = ![4,3,2,2,1] := by
  funext i
  change (Finset.univ.filter (fun b => i.val < (![5,4,2,1] : Fin 4 → ℕ) b)).card = _
  revert i
  decide

end
end TrimmedKeyl487
