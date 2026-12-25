import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Exp

open scoped BigOperators
open Finset Classical
namespace TrimmedKeyl487
noncomputable section
variable {Ω I : Type} [Fintype Ω]

def finiteChance (P : Ω → Prop) : ℝ := 𝔼 x, if P x then (1:ℝ) else 0

theorem chanceMono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    finiteChance P ≤ finiteChance Q := by
  exact Finset.expect_le_expect fun x _ => by
    by_cases hp : P x
    · simp [hp,h x hp]
    · simp [hp]; split <;> simp

theorem chanceOr (P Q : Ω → Prop) :
    finiteChance (fun x => P x ∨ Q x) ≤ finiteChance P + finiteChance Q := by
  unfold finiteChance
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq]

theorem chanceUnion (s : Finset I) (P : I → Ω → Prop) :
    finiteChance (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, finiteChance (P i) := by
  unfold finiteChance
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro x _
  have h0 (i) (_ : i ∈ s) : 0 ≤ (if P i x then (1:ℝ) else 0) := by split <;> simp
  split
  · next h =>
      obtain ⟨i,hi,hp⟩ := h
      simpa only [hp,↓reduceIte] using Finset.single_le_sum h0 hi
  · exact Finset.sum_nonneg h0

theorem chanceChernoff (f : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (b a : ℝ)
    (h : (𝔼 x, Real.exp (t*f x)) ≤ Real.exp a) :
    finiteChance (fun x => b < f x) ≤ Real.exp (a-t*b) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),finiteChance,Finset.expect_mul]
  refine le_trans (Finset.expect_le_expect fun x _ => ?_) h
  split
  · next hx => rw [one_mul]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le ht)
  · rw [zero_mul]; exact (Real.exp_pos _).le

end
end TrimmedKeyl487
