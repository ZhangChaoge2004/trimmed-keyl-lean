import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset
namespace TrimmedKeyl487
noncomputable section
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

theorem uniformProduct (f : I → Ω → ℝ) :
    (𝔼 x : I → Ω, ∏ i, f i (x i)) = ∏ i, 𝔼 b : Ω, f i b := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum,
    prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

def signBit (b : Bool) : ℝ := if b then 1 else -1

theorem signBitSquare (b : Bool) : (signBit b)^2 = 1 := by cases b <;> norm_num [signBit]

theorem signCosh (c : ℝ) : (𝔼 b : Bool, Real.exp (c*signBit b)) = Real.cosh c := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  simp [signBit,Real.cosh_eq]

def signSum (c : I → ℝ) (x : I → Bool) : ℝ := ∑ i, c i * signBit (x i)

theorem signMGF (c : I → ℝ) (t : ℝ) :
    (𝔼 x : I → Bool, Real.exp (t*signSum c x)) ≤
      Real.exp (t^2*(∑ i, c i ^ 2)/2) := by
  have h (x : I → Bool) : Real.exp (t*signSum c x) =
      ∏ i, Real.exp (t*c i * signBit (x i)) := by
    rw [signSum,Finset.mul_sum,Real.exp_sum]
    simp only [mul_assoc]
  simp_rw [h]
  rw [uniformProduct (fun i b => Real.exp (t*c i * signBit b))]
  simp only [signCosh]
  have ht : t^2*(∑ i, c i ^ 2)/2 = ∑ i, (t*c i)^2/2 := by
    simp only [mul_pow,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
  rw [ht,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.cosh_pos _).le)
    (fun _ _ => Real.cosh_le_exp_half_sq _)

end
end TrimmedKeyl487
