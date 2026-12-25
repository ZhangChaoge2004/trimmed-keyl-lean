import Papers.TrimmedKeyl487.OURecord

open QIT Matrix MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {f n r : ℕ} {Y : Type} [MeasurableSpace Y] {α ε : ℝ}
  (M : GeneralPOVM Y (Word (2*f) n))

theorem ouBudgetAux [NeZero (2*f)] (t : f < 2*f) (hr : 0 < r) (hk : 2*r ≤ f)
    (ha : 0 ≤ α) (hu : α ≤ 1) :
    Integrable (ouRecordEntropy M t r α) (recordPrior M r) ∧
    (∫ z, ouRecordEntropy M t r α z ∂recordPrior M r) ≤
      2 * α^2 / f * ((n : ℝ)*r + n*((n : ℝ)-1)/r) := by
  have k : r ≤ f := by omega
  obtain ⟨hi,hb⟩ := posteriorBudgetAux M t.le hr hk
  have hj := hi.const_mul (α^2)
  have he : Integrable (ouRecordEntropy M t r α) (recordPrior M r) := by
    apply hj.mono' (ouRecordMeasurable M t r α).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (ouRecordNonneg M t k ha hu z)]
    exact ouRecordUpper M t k ha hu z
  have hh := integral_mono he hj (ouRecordUpper M t k ha hu)
  rw [integral_const_mul] at hh
  refine ⟨he,hh.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg α)).trans_eq ?_)⟩
  ring

theorem plantedEntropyBudget (hr : 0 < r) (hk : 2*r ≤ f) (he : 0 < ε) (hs : ε ≤ 1/1024) :
    letI : NeZero (2*f) := ⟨by omega⟩
    let t : f < 2*f := by omega
    (∫ z, ouRecordEntropy M t r (256*ε) z ∂recordPrior M r) ≤
      2 * (256*ε)^2 / f * ((n : ℝ)*r + n*((n : ℝ)-1)/r) := by
  let : NeZero (2*f) := ⟨by omega⟩
  obtain ⟨ha,hu,_⟩ := plantedScale he hs
  exact (ouBudgetAux M (by omega) hr hk ha.le (hu.trans (by norm_num))).2

end
end TrimmedKeyl487
