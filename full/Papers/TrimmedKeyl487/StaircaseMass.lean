import Papers.TrimmedKeyl487.StaircaseStep

namespace TrimmedKeyl487
noncomputable section

theorem stairHalfStep (d : ℕ) : (d+2)^2/2 = d^2/2 + 2*(d+1) := by
  rw [show (d+2)^2 = d^2 + 4*(d+1) by ring]
  omega

theorem stairMassEq (d : ℕ) : stairMass d = ((d^2/2 : ℕ):ℝ) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [stairMass]
  | one => norm_num [stairMass,stairShift]
  | more d ih _ =>
    rw [stairMassStep,ih,stairHalfStep]
    push_cast
    rfl

end
end TrimmedKeyl487
