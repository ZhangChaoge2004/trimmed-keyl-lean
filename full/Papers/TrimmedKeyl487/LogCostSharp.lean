import Papers.TrimmedKeyl487.LogCostSeries
import Mathlib.Tactic.Positivity

namespace TrimmedKeyl487

theorem logCostGeometric {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1) :
    -t - Real.log (1-t) ≤ t^2 / (2*(1-t)) := by
  have hs := logCostHasSum (show |t| < 1 by rwa [abs_of_nonneg h0])
  have hb := (hasSum_geometric_of_lt_one h0 ht).mul_left (t^2/2)
  rw [div_mul_eq_div_div,div_eq_mul_inv (t^2/2)]
  refine hasSum_le (fun m => ?_) hs hb
  rw [pow_add,pow_two]
  calc
    _ ≤ t^m * (t*t) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (le_add_of_nonneg_left (by positivity))
    _ = _ := by ring

theorem logCostSeriesQuadratic {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1/2) :
    -t - Real.log (1-t) ≤ t^2 / (2*(1-t)) ∧ t^2 / (2*(1-t)) ≤ t^2 := by
  refine ⟨logCostGeometric h0 (by linarith),?_⟩
  exact div_le_self (sq_nonneg _) (by linarith)

end TrimmedKeyl487
