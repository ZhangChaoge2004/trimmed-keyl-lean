import Papers.TrimmedKeyl487.FrobeniusCost

open QIT MeasureTheory
namespace TrimmedKeyl487
noncomputable section

theorem noUniformCost (B : ℝ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/1024) :
    ∃ d : ℕ, 9 ≤ d ∧
      ∀ (N : ℕ) (Y : Type) [MeasurableSpace Y] (M : GeneralPOVM Y (Word d N)),
        fixedSuccess M 1 1 d ε (1/3) → B < N := by
  have hc : 0 < lowerConstant := by unfold lowerConstant; positivity
  obtain ⟨d,hd⟩ := exists_nat_gt (max (9:ℝ) ((B/lowerConstant)^2))
  obtain ⟨hd1,hd2⟩ := max_lt_iff.mp hd
  have hd' : 9 ≤ d := by exact_mod_cast hd1.le
  have hb : B < lowerConstant * Real.sqrt d :=
    (div_lt_iff₀' hc).mp (Real.lt_sqrt_of_sq_lt hd2)
  refine ⟨d,hd',fun N Y _ M hm => hb.trans_le ?_⟩
  exact frobeniusCost M hd' (by linarith) le_rfl he he' hm

end
end TrimmedKeyl487
