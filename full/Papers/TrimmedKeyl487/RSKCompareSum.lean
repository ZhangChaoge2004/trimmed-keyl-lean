import Papers.TrimmedKeyl487.RSKLossSum

namespace TrimmedKeyl487
open scoped Classical
variable {d n ℓ : ℕ} {c : Composition ℓ}

theorem rskCompareSum {n K v : ℕ} (hv : 0 < v) (hvn : v ≤ n)
    (h : 2 * rskTailBase n K < 1 / 8) :
    (∑ ℓ ∈ Finset.Icc v n, (2:ℝ)^(ℓ-1) * rskTailBase n K ^ ℓ) <
      (1/2 : ℝ) * (∑' j : ℕ, (1/8 : ℝ)^(v+j)) := by
  calc
    _ < ∑ ℓ ∈ Finset.Icc v n, (1/2 : ℝ) * (1/8 : ℝ)^ℓ :=
      Finset.sum_lt_sum_of_nonempty ⟨v,Finset.mem_Icc.mpr ⟨le_rfl,hvn⟩⟩
        (fun _ hℓ => rskLayerStrict (hv.trans_le (Finset.mem_Icc.mp hℓ).1) h)
    _ ≤ _ := by
      rw [← Finset.mul_sum,← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
      exact mul_le_mul_of_nonneg_left ((rskTailSummable v).sum_le_tsum _
        (fun _ _ => by positivity)) (by norm_num)

theorem rskEmptyTail (p : Fin d → ℝ) {n K v : ℕ} (hv : 0 < v) (h : d ≤ K ∨ n < v) :
    rskProb p (fun w : Fin n → Fin d => v ≤ loss (rskDiagram w) K) = 0 := by
  have he (w : Fin n → Fin d) : ¬ v ≤ loss (rskDiagram w) K := by
    rcases h with hk | hn
    · rw [rskNoLoss w K hk]
      exact not_le.mpr hv
    · exact not_le.mpr ((rskLossBound w K).trans_lt hn)
  simp [rskProb,he]

end TrimmedKeyl487
