import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TrimmedKeyl487

theorem logCostHasSum {t : ℝ} (ht : |t| < 1) :
    HasSum (fun m : ℕ => t^(m+2) / ((m:ℝ)+2)) (-t - Real.log (1-t)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one ht
  rw [← hasSum_nat_add_iff' 1] at h
  convert! h using 1
  · funext m
    push_cast
    rw [add_assoc (m:ℝ),one_add_one_eq_two]
  · simp
    ring

theorem logCostSeries {t : ℝ} (ht : |t| < 1) :
    -t - Real.log (1-t) = ∑' m : ℕ, t^(m+2) / ((m:ℝ)+2) :=
  (logCostHasSum ht).tsum_eq.symm

end TrimmedKeyl487
