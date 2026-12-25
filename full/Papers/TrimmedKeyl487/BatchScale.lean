import Papers.TrimmedKeyl487.RateRegions

namespace TrimmedKeyl487
noncomputable section
variable {r F P L : ℝ}

theorem rankPowers (hr : 0 ≤ r) (hf : 1 ≤ F) (hp : 0 < P) :
    rankCost r F P = Real.sqrt (r*P) * Real.sqrt F ∧
    rankCost r F P = Real.sqrt (F*P) * Real.sqrt r ∧
    rankCost r F P ^ 2 = r * (F*P) ∧ F*P ≤ (1+F)*P ∧ (1+F)*P ≤ 2*(F*P) := by
  have hf0 : 0 ≤ F := by linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← Real.sqrt_mul (mul_nonneg hr hp.le),rankCost]
    congr 1
    ring
  · rw [← Real.sqrt_mul (mul_nonneg hf0 hp.le),rankCost]
    congr 1
    ring
  · rw [rankSquared hr hf0 hp.le,mul_assoc]
  · linarith
  · linarith [mul_le_mul_of_nonneg_right hf hp.le]

def batchScale (r F P L : ℝ) :=
  P + min (Real.sqrt L * rankCost r F P) (L^(1/3:ℝ) * saturatedCost F P)

theorem batchSwitch (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P) (hl : 0 < L) :
    batchScale r F P L = P + L^(1/3:ℝ) * saturatedCost F P ↔
      (L^(1/3:ℝ))^2 * criticalRank F P ≤ L*r := by
  have hx : 0 ≤ L^(1/3:ℝ) * saturatedCost F P := by unfold saturatedCost; positivity
  have hy : 0 ≤ Real.sqrt L * rankCost r F P := by unfold rankCost; positivity
  rw [batchScale,add_right_inj,min_eq_right_iff,
    ← pow_le_pow_iff_left₀ hx hy (by decide : 2 ≠ 0),
    mul_pow,mul_pow,Real.sq_sqrt hl.le,rankSquared hr hf.le hp.le,saturatedSquared hf.le hp.le]
  rw [← mul_assoc,show L*(r*F*P)=L*r*(F*P) by ring]
  exact mul_le_mul_iff_left₀ (mul_pos hf hp)

end
end TrimmedKeyl487
