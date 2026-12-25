import Papers.TrimmedKeyl487.RSKTailSeries
import Mathlib.Algebra.BigOperators.Intervals

namespace TrimmedKeyl487
open scoped Classical
variable {d n ℓ : ℕ} {c : Composition ℓ}

theorem rskLossSum (p : Fin d → ℝ) (n K v : ℕ) :
    rskProb p (fun w : Fin n → Fin d => v ≤ loss (rskDiagram w) K) =
      ∑ ℓ ∈ Finset.Icc v n, rskProb p (fun w : Fin n → Fin d => loss (rskDiagram w) K = ℓ) := by
  unfold rskProb
  rw [Finset.sum_comm (s := Finset.Icc v n)]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : v ≤ loss (rskDiagram w) K
  · rw [Finset.sum_eq_single_of_mem (loss (rskDiagram w) K)
      (Finset.mem_Icc.mpr ⟨h,rskLossBound w K⟩)]
    · simp [h]
    · intro i _ hi
      simp [Ne.symm hi]
  · simp only [h,↓reduceIte]
    symm
    exact Finset.sum_eq_zero fun i hi => ite_eq_right
      (show loss (rskDiagram w) K ≠ i from fun he => h (he.symm ▸ (Finset.mem_Icc.mp hi).1))

theorem rskLossUpper (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (n K v : ℕ) (hv : 0 < v) :
    rskProb p (fun w : Fin n → Fin d => v ≤ loss (rskDiagram w) K) ≤
      ∑ ℓ ∈ Finset.Icc v n, (2:ℝ)^(ℓ-1) * rskTailBase n K ^ ℓ := by
  rw [rskLossSum]
  exact Finset.sum_le_sum fun ℓ h => rskLayerProb p hp hn n K ℓ
    (hv.trans_le (Finset.mem_Icc.mp h).1)

end TrimmedKeyl487
