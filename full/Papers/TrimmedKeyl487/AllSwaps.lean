import Papers.TrimmedKeyl487.TailPerm

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def swaps (d n : ℕ) : CMatrix (Word d n) :=
  ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else placeAction d (Equiv.swap i j)

theorem swapsHead (d n : ℕ) :
    (∑ j : Fin (n+1), if 0 = j then 0 else placeAction d (Equiv.swap 0 j)) =
      headExchange d n := by
  rw [Fin.sum_univ_succ,ite_eq_left rfl,zero_add,headSwapSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ite_eq_right (Ne.symm j.succ_ne_zero)

theorem swapsTail (d n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i.succ = j.succ then 0
      else placeAction d (Equiv.swap i.succ j.succ)) =
    (1 : CMatrix (Fin d)) ⊗ₖ swaps d n := by
  rw [swaps,kronSumRight]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kronSumRight]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,kronecker_zero]
    rfl
  · rw [ite_eq_right h,ite_eq_right ((Fin.succ_injective _).ne h),← tailSwap,tailPlace]

theorem swapsStep (d n : ℕ) :
    swaps d (n+1) = (1 : CMatrix (Fin d)) ⊗ₖ swaps d n + (2 : ℂ) • headExchange d n := by
  have he : (∑ i : Fin n, if i.succ = 0 then 0 else placeAction d (Equiv.swap i.succ 0)) =
      headExchange d n := by
    rw [headSwapSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ite_eq_right i.succ_ne_zero,Equiv.swap_comm]
  rw [swaps,Fin.sum_univ_succ,swapsHead]
  simp_rw [Fin.sum_univ_succ (n := n)]
  rw [Finset.sum_add_distrib,he,swapsTail,two_smul]
  abel

theorem casimirSwaps (d n : ℕ) :
    casimirOp d n = ((n : ℂ) * d) • (1 : CMatrix (Word d n)) + swaps d n := by
  induction n with
  | zero => simp [casimirOp,genUnit,copyGenerator,swaps]
  | succ n ih =>
    rw [casimirStep,ih,kronecker_add,kronecker_smul,one_kronecker_one,swapsStep,Nat.cast_succ,
      add_mul,one_mul,add_smul]
    change _ = ((n : ℂ) * d) • (1 : CMatrix (Fin d × Word d n)) +
      (d : ℂ) • (1 : CMatrix (Fin d × Word d n)) +
      ((1 : CMatrix (Fin d)) ⊗ₖ swaps d n + (2 : ℂ) • headExchange d n)
    abel

end
end TrimmedKeyl487
