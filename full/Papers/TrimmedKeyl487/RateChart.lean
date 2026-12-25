import Papers.TrimmedKeyl487.RateBoundary

namespace TrimmedKeyl487
noncomputable section
variable {P r F : ℝ}

theorem rankMeeting (hr : 0 ≤ r) (hf : 0 ≤ F) (hp : 0 < P) :
    rankCost r F P = P ↔ r*F = P := by
  rw [le_antisymm_iff,rankLEPrecision hr hf hp,precisionLERank hr hf hp,← le_antisymm_iff]

theorem saturatedMeeting (hf : 0 ≤ F) (hp : 0 < P) :
    saturatedCost F P = P ↔ F = Real.sqrt P := by
  rw [le_antisymm_iff,saturatedLEPrecision hf hp,precisionLESaturated hf hp,
    show F = Real.sqrt P ↔ F ≤ Real.sqrt P ∧ Real.sqrt P ≤ F from le_antisymm_iff,Real.le_sqrt hf hp.le,Real.sqrt_le_iff]
  simp only [hf,true_and]

theorem tripleMeeting (hr : 0 ≤ r) (hf : 0 ≤ F) (hp : 0 < P) :
    rankCost r F P = P ∧ saturatedCost F P = P ↔
      r = Real.sqrt P ∧ F = Real.sqrt P := by
  rw [rankMeeting hr hf hp,saturatedMeeting hf hp]
  constructor
  · rintro ⟨hb,rfl⟩
    exact ⟨mul_right_cancel₀ (Real.sqrt_pos.mpr hp).ne'
      (hb.trans (Real.mul_self_sqrt hp.le).symm),rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨Real.mul_self_sqrt hp.le,rfl⟩

theorem chartLogLines (hr : 0 < r) (hf : 0 < F) (hp : 0 < P) :
    (r*F = P ↔ Real.log r + Real.log F = Real.log P) ∧
    (F = Real.sqrt P ↔ Real.log F = Real.log P / 2) ∧
    (r = criticalRank F P ↔ 3 * Real.log r = Real.log F + Real.log P) := by
  have hu : 0 < criticalRank F P := by unfold criticalRank; positivity
  have he : Real.log (criticalRank F P) = (1/3:ℝ)*(Real.log F + Real.log P) := by
    rw [criticalRank,Real.log_rpow (mul_pos hf hp),Real.log_mul hf.ne' hp.ne']
  refine ⟨?_,?_,?_⟩
  · rw [← Real.log_mul hr.ne' hf.ne']
    exact ⟨congrArg Real.log,Real.log_injOn_pos (mul_pos hr hf) hp⟩
  · rw [← Real.log_sqrt hp.le]
    exact ⟨congrArg Real.log,Real.log_injOn_pos hf (Real.sqrt_pos.mpr hp)⟩
  constructor
  · intro h
    rw [h,he]
    ring
  intro h
  exact Real.log_injOn_pos hr hu (by rw [he]; linarith)

end
end TrimmedKeyl487
