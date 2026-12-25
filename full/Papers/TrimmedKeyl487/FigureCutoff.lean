import Papers.TrimmedKeyl487.FigureSplit

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} (hd : 5 ≤ d)

include hd in
theorem figureCutoff : 5 ≤ cutoff d 12 := by
  have he : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hs : (3:ℝ) ≤ Real.sqrt 12 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  apply le_min hd
  have hge : (5:ℝ) ≤ 4 * Real.exp 1 * Real.sqrt (12 : ℕ) := by
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  exact_mod_cast hge.trans (Nat.le_ceil _)

theorem figureActual :
    let h := figureColumns hd
    let K := cutoff d 12
    rowAt h K = 0 ∧ rowSize (shortCols h K) = rowSize h ∧ discarded h K = 0 := by
  have he : rowAt (figureColumns hd) (cutoff d 12) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro i _
    exact not_lt.mpr ((show (figureColumns hd i).val ≤ 5 from
      (by decide : ∀ j : Fin 4, (![5,4,2,1] : Fin 4 → ℕ) j ≤ 5) i).trans (figureCutoff hd))
  exact ⟨he,noLongColumn _ (figureColumnsSorted hd) _ he⟩

end
end TrimmedKeyl487
