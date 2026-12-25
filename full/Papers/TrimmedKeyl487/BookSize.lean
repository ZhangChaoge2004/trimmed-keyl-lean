import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TrimmedKeyl487
noncomputable section
variable {k a : ℕ}

def bookSize (k : ℕ) := ⌊Real.exp ((k:ℝ)/64)⌋₊

theorem bookFloor (k : ℕ) :
    1 ≤ bookSize k ∧ (bookSize k:ℝ) ≤ Real.exp ((k:ℝ)/64) ∧
    (1/2:ℝ)*Real.exp ((k:ℝ)/64) ≤ bookSize k := by
  have hp : 1 ≤ bookSize k :=
    Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_exp (by positivity))
  have hp' : (1:ℝ) ≤ bookSize k := by exact_mod_cast hp
  refine ⟨hp,Nat.floor_le (Real.exp_pos _).le,?_⟩
  have h : Real.exp ((k:ℝ)/64) < bookSize k + (1:ℝ) := Nat.lt_floor_add_one _
  linarith

theorem bookLe (ha : 1 ≤ a) (h : (k:ℝ) ≤ Real.log a) : bookSize k ≤ a := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have he : Real.exp ((k:ℝ)/64) ≤ a := by
    rw [← Real.le_log_iff_exp_le (by linarith : 0 < (a:ℝ))]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact_mod_cast (bookFloor k).2.1.trans he

theorem pairCountBudget (k : ℕ) :
    ((bookSize k).choose 2 : ℝ) * (4 * Real.exp (-(k:ℝ)/8)) ≤
      2 * (bookSize k:ℝ)^2 * Real.exp (-(k:ℝ)/8) ∧
    2 * (bookSize k:ℝ)^2 * Real.exp (-(k:ℝ)/8) ≤ 2 * Real.exp (-3*k/32) := by
  have h : (bookSize k).choose 2 * 2 ≤ (bookSize k)^2 := by
    rw [Nat.choose_two_right,sq]
    exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h' : ((bookSize k).choose 2:ℝ) * 2 ≤ (bookSize k:ℝ)^2 := by exact_mod_cast h
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h' (Real.exp_pos (-(k:ℝ)/8)).le]
  calc
    _ ≤ 2 * Real.exp ((k:ℝ)/64)^2 * Real.exp (-(k:ℝ)/8) := by
      have hu := (bookFloor k).2.1
      gcongr
    _ = _ := by
      rw [sq,mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      ring

theorem pairCountSmall (hk : 8 ≤ k) : 2 * Real.exp (-3*k/32) < 1 := by
  have h : (8:ℝ) ≤ k := by exact_mod_cast hk
  rw [neg_mul,neg_div,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
  exact (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)).mp
    (by linarith [Real.log_two_lt_d9])

end
end TrimmedKeyl487
