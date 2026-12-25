import Papers.TrimmedKeyl487.RSKAverageMass
import Mathlib.Tactic.Positivity

namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ}

def rskSameLetters (u w : Fin n → Fin d) : Prop := (List.ofFn w).Perm (List.ofFn u)

theorem rskSamePerm (u w : Fin n → Fin d) (σ : Equiv.Perm (Fin n)) :
    rskSameLetters u (w ∘ σ) ↔ rskSameLetters u w :=
  ⟨fun h => (σ.ofFn_comp_perm w).symm.trans h,fun h => (σ.ofFn_comp_perm w).trans h⟩

theorem rskConditionalMass (p : Fin d → ℝ) (u : Fin n → Fin d) :
    (n.factorial : ℝ) * rskProb p (fun w => rskSameLetters u w ∧ StrictAnti w) =
      if (List.ofFn u).Nodup then rskProb p (rskSameLetters u) else 0 := by
  rw [rskAverageMass p _ (rskSamePerm u)]
  have he : (fun w => rskSameLetters u w ∧ (List.ofFn w).Nodup) =
      (fun w => rskSameLetters u w ∧ (List.ofFn u).Nodup) := by
    funext w
    exact propext (and_congr_right fun h => List.Perm.nodup_iff h)
  rw [he]
  by_cases hu : (List.ofFn u).Nodup <;> simp [rskProb,hu]

theorem rskConditionalProb (p : Fin d → ℝ) (u : Fin n → Fin d)
    (h : 0 < rskProb p (rskSameLetters u)) :
    rskProb p (fun w => rskSameLetters u w ∧ StrictAnti w) / rskProb p (rskSameLetters u) =
      if (List.ofFn u).Nodup then 1 / (n.factorial : ℝ) else 0 := by
  have he := rskConditionalMass p u
  have hp : 0 < (n.factorial : ℝ) := by positivity
  by_cases hu : (List.ofFn u).Nodup
  · rw [ite_eq_left hu] at he ⊢
    rw [div_eq_div_iff h.ne' hp.ne',one_mul,mul_comm]
    exact he
  · rw [ite_eq_right hu] at he ⊢
    rw [(mul_eq_zero.mp he).resolve_left hp.ne',zero_div]

end TrimmedKeyl487
