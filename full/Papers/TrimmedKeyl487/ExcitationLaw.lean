import Papers.TrimmedKeyl487.ExcitationAverage

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def excitationProb (v : PureVector (Option α)) (n j : ℕ) :=
  excitationAvg v n (fun k => if k = j then 1 else 0)

theorem excitationProb_eq_sum (v : PureVector (Option α)) (n j : ℕ) :
    excitationProb v n j =
      ∑ w : TensorPower (Option α) n with excitationCount (α := α) n w = j,
        ‖(v.tensorPower n).amp w‖^2 := by
  simp only [excitationProb,excitationAvg,Finset.sum_filter,mul_ite,mul_one,mul_zero]

theorem excitationBinomial (v : PureVector (Option α)) {p : ℝ} (hp : ‖v.amp none‖^2 = 1-p)
    (n j : ℕ) : excitationProb v n j = (n.choose j : ℝ) * p^j * (1-p)^(n-j) := by
  unfold excitationProb
  induction n generalizing j with
  | zero =>
    rw [avgZero]
    cases j <;> simp
  | succ n ih =>
    rw [avgSucc v hp]
    cases j with
    | zero =>
      have hz : excitationAvg v n (fun _ => 0) = 0 := by simp [excitationAvg]
      simp only [Nat.succ_ne_zero,↓reduceIte,hz,ih,Nat.choose_zero_right,
        Nat.cast_one,pow_zero,Nat.sub_zero,pow_succ]
      ring
    | succ j =>
      simp only [Nat.succ.injEq,ih,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
      by_cases h : j < n
      · have he : n - j = n - (j+1) + 1 := by omega
        rw [he,pow_succ (1-p),pow_succ p]
        ring
      · rw [Nat.choose_eq_zero_of_lt (show n < j+1 by omega),Nat.cast_zero,pow_succ p]
        ring

end
end TrimmedKeyl487
