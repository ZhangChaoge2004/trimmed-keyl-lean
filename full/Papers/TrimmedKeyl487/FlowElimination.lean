import Papers.TrimmedKeyl487.EtaSlope

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

variable [NeZero d]

theorem flowElimination {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    flowSlope h A t ≤ (1/2:ℝ) • flowBracket h A A t +
      (etaSlope t/2) • (flowBracket h A (A*A) t + (2 * flowShift h A) • flowL h A t) := by
  obtain ⟨hu,hv⟩ := twoFlows h ha hn ht
  obtain ⟨hp,he⟩ := etaMultiplier ht ht1
  have hc := smul_le_smul_of_nonneg_left hv hp
  rw [smul_smul,he] at hc
  exact hu.trans (add_le_add le_rfl hc)

end
end TrimmedKeyl487
