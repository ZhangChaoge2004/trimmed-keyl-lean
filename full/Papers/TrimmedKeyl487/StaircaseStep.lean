import Papers.TrimmedKeyl487.Output

namespace TrimmedKeyl487
noncomputable section

def stairShift {d : ℕ} (i : Fin d) : ℝ := (d:ℝ) - 1 - 2*i.val

def stairMass (d : ℕ) := ∑ i : Fin d, |stairShift i|

theorem stairMassStep (d : ℕ) : stairMass (d+2) = stairMass d + 2*((d:ℝ)+1) := by
  have hlo : stairShift (0 : Fin (d+2)) = (d:ℝ)+1 := by simp [stairShift]; ring
  have hhi : stairShift (Fin.last d).succ = -((d:ℝ)+1) := by
    simp [stairShift]; ring
  have hmid (i : Fin d) : stairShift i.castSucc.succ = stairShift i := by
    simp [stairShift]; ring
  unfold stairMass
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, hlo, hhi,abs_neg,
    abs_of_nonneg (show (0:ℝ) ≤ d+1 by positivity)]
  simp_rw [hmid]
  ring

end
end TrimmedKeyl487
