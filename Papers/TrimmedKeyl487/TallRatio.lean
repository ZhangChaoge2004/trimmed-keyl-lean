import Papers.TrimmedKeyl487.Shape
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.Exponential

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {d N n h : ℕ}

theorem factorialLower (h : ℕ) : ((h : ℝ) / Real.exp 1)^h ≤ h.factorial := by
  have he := Real.pow_div_factorial_le_exp h (by positivity) h
  rw [div_le_iff₀ (by positivity)] at he
  rw [div_pow,div_le_iff₀ (by positivity),← Real.exp_nat_mul, mul_one,mul_comm]
  exact he

theorem tallColumnRatio (hn : n ≤ N) (hd : h ≤ d) (hk : cutoff d N < h) :
    (n.choose h : ℝ) / h.factorial ≤ (1/16 : ℝ)^h := by
  have hceil : ⌈4 * Real.exp 1 * Real.sqrt N⌉₊ < h := by
    unfold cutoff at hk
    omega
  have he : 4 * Real.exp 1 * Real.sqrt N ≤ (h : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil.le)
  have hs : 4 * Real.sqrt N ≤ (h : ℝ) / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos _),mul_right_comm]
    exact he
  have hs' : (n : ℝ) ≤ 1/16 * ((h : ℝ) / Real.exp 1)^2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hs 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hsq
    linarith [show (n:ℝ) ≤ N by exact_mod_cast hn]
  refine (div_le_div_of_nonneg_right (Nat.choose_le_pow_div h n) (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity),mul_assoc,← pow_two]
  apply (pow_le_pow_left₀ (by positivity) hs' h).trans
  rw [mul_pow,← pow_mul,mul_comm 2 h,pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (factorialLower h) 2) (by positivity)

theorem decayStep (h v : ℕ) :
    (1/16:ℝ)^h * (1/8:ℝ)^(v-h) ≤ (1/8:ℝ)^v * (1/2:ℝ)^h := by
  rw [show (1/16:ℝ) = 1/8 * (1/2) by norm_num,mul_pow,mul_right_comm,← pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)

theorem heightSum (n : ℕ) : ∑ h ∈ Finset.Ico 1 (n+1), (1/2:ℝ)^h ≤ 1 := by
  have he : ∑ h ∈ Finset.Ico 1 (n+1), (1/2:ℝ)^h = 1 - (1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n+1),ih,pow_succ]
      ring
  rw [he]
  exact sub_le_self _ (by positivity)

end
end TrimmedKeyl487
