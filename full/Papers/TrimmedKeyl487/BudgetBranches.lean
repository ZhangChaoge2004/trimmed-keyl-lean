import Papers.TrimmedKeyl487.RecordUnionBound
import Papers.TrimmedKeyl487.RateBoundary

namespace TrimmedKeyl487
variable {N q r F L ε : ℝ}

theorem budgetBranches (hr : 0 ≤ r) (hf : 0 ≤ F) (hl : 0 < L) (he : 0 < ε)
    (hb : 256 * TKBounds.rate r F L ε ≤ N) :
    (r ≤ (F*L/ε^2)^(1/3:ℝ) → 256 * Real.sqrt (r*F*L) / ε ≤ N) ∧
    ((F*L/ε^2)^(1/3:ℝ) < r → 256 * (F*L/ε^2)^(2/3:ℝ) ≤ N) := by
  let P := L/ε^2
  have hp : 0 < P := by unfold P; positivity
  rw [rateInPrecision hr hf hl.le he] at hb
  have hm : 256 * min (rankCost r F P) (saturatedCost F P) ≤ N := by
    change 256 * (P + min (rankCost r F P) (saturatedCost F P)) ≤ N at hb
    linarith
  have ha : rankCost r F P = Real.sqrt (r*F*L) / ε := by
    rw [rankCost,show r*F*P = r*F*L/ε^2 by unfold P; ring, Real.sqrt_div (by positivity),
      Real.sqrt_sq he.le]
  have hs : saturatedCost F P = (F*L/ε^2)^(2/3:ℝ) := by
    unfold P saturatedCost
    rw [← mul_div_assoc]
  have hc : criticalRank F P = (F*L/ε^2)^(1/3:ℝ) := by
    unfold P criticalRank
    rw [← mul_div_assoc]
  rw [← hc,← hs,mul_div_assoc,← ha]
  rcases hf.eq_or_lt with hz | hf'
  · subst F
    obtain ⟨hu,hv,_⟩ := zeroBudget r P
    rw [hu,hv,min_self] at hm
    simp only [hu,hv]
    exact ⟨fun _ => hm,fun _ => hm⟩
  constructor
  · intro h
    rwa [min_eq_left ((rankLESaturated hr hf' hp).mpr h)] at hm
  · intro h
    rwa [min_eq_right ((saturatedLERank hr hf' hp).mpr h.le)] at hm

theorem budgetCeiling (n : ℕ) (hn : 0 < n) :
    (⌈4 * Real.exp 1 * Real.sqrt n⌉₊ : ℝ) ≤ 12 * Real.sqrt n := by
  have hs : (1:ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hn
  have he : 4 * Real.exp 1 ≤ 11 := by linarith [Real.exp_one_lt_d9]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.exp 1 * Real.sqrt n by positivity)
  linarith [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg n)]

end TrimmedKeyl487
