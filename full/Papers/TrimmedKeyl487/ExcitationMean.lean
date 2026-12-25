import Papers.TrimmedKeyl487.ExcitationLaw

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem avgShift (v : PureVector (Option α)) (n : ℕ) :
    excitationAvg v n (fun i => ↑(i+1)) = excitationAvg v n Nat.cast + 1 := by
  simp only [excitationAvg,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Finset.sum_add_distrib,
    ampMass]

theorem excitationMean (v : PureVector (Option α)) {p : ℝ} (hp : ‖v.amp none‖^2 = 1-p)
    (n : ℕ) : excitationAvg v n Nat.cast = (n:ℝ) * p := by
  induction n with
  | zero => simp [avgZero]
  | succ n ih =>
    rw [avgSucc v hp,avgShift,ih,Nat.cast_succ]
    ring

end
end TrimmedKeyl487
