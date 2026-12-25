import QIT.Symmetry.SymmetricSubspace

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}

def profileWeight (p : TensorPowerProfile (Option α) n) : ℕ :=
  ∑ i : α, p.1 (some i)

theorem profileTotal (p : TensorPowerProfile (Option α) n) :
    p.1 none + profileWeight p = n := by
  have h := tensorPowerTypeProfile_sum_of_mem_profiles (a := Option α) n p.2
  rw [Fintype.sum_option] at h
  exact h

def excitationCount (n : ℕ) (w : TensorPower (Option α) n) : ℕ :=
  ∑ i : α, tensorPowerTypeProfile (a := Option α) n w (some i)

theorem excitationCount_le (n : ℕ) (w : TensorPower (Option α) n) :
    excitationCount (α := α) n w ≤ n := by
  have h := tensorPowerTypeProfile_sum (a := Option α) n w
  rw [Fintype.sum_option] at h
  exact (Nat.le_add_left _ _).trans_eq h

theorem excitationCount_none (w : TensorPower (Option α) n) :
    excitationCount (α := α) (n+1) (none,w) = excitationCount (α := α) n w := by
  simp only [excitationCount,tensorPowerTypeProfile_succ,reduceCtorEq,↓reduceIte,zero_add]

theorem excitationCount_some (i : α) (w : TensorPower (Option α) n) :
    excitationCount (α := α) (n+1) (some i,w) = excitationCount (α := α) n w + 1 := by
  simp only [excitationCount,tensorPowerTypeProfile_succ,Option.some.injEq,Finset.sum_add_distrib]
  simp [eq_comm,add_comm]

end
end TrimmedKeyl487
