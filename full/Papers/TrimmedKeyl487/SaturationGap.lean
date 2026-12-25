import Papers.TrimmedKeyl487.RegimeGap

open QIT MeasureTheory TKBounds
namespace TrimmedKeyl487
noncomputable section

theorem saturationAloneFails (C : ℝ) (hc : 0 < C) :
    ∃ (m : ℕ) (_ : NeZero (m^2)), 1024 ≤ m ∧
      2 ≤ m^2 ∧ 0 < 1/(m:ℝ) ∧ 1/(m:ℝ) ≤ 1/1024 ∧
      Real.log (2*(↑(1:ℕ):ℝ)) ≤ (1/9:ℝ)*(↑(m^2:ℕ):ℝ)*min (↑(m^2:ℕ):ℝ) 1 ∧
      criticalRank 1 (exampleP m) < (↑(m^2:ℕ):ℝ) ∧
      (∃ N : ℕ, 1 ≤ N ∧ (N:ℝ) ≤ 257*(exampleP m + saturatedCost 1 (exampleP m)) ∧
        fixedSuccess (trimmedPOVM (m^2) N) (m^2) 1 1 (1/m) (1/3)) ∧
      (∀ (N : ℕ) (Y : Type) [MeasurableSpace Y] (E : GeneralPOVM Y (Word (m^2) N)),
        fixedSuccess E (m^2) 1 1 (1/m) (1/3) → C * saturatedCost 1 (exampleP m) < N) := by
  obtain ⟨m,hm,hg⟩ := exampleGap hc
  obtain ⟨hd,he,hs,hL⟩ := exampleParameters hm
  have h1 : 1 ≤ m^2 := by omega
  let : NeZero (m^2) := ⟨by omega⟩
  have hb := matchedRate (d:=m^2) (r:=m^2) (M:=1) (F:=1) (ε:=1/(m:ℝ)) (δ:=1/3)
    hd h1 le_rfl le_rfl le_rfl (by exact_mod_cast h1) he hs (by norm_num) le_rfl hL
  dsimp only at hb
  rw [exampleRate hm] at hb
  exact ⟨m,inferInstance,hm,hd,he,hs,hL,exampleRankLarge hm,hb.1,
    fun N Y _ E h => hg.trans_le (hb.2 N Y E h)⟩

end
end TrimmedKeyl487
