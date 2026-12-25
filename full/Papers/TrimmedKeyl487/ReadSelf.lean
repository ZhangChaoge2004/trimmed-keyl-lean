import Papers.TrimmedKeyl487.ReadEnergy

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem readSelf {A : CMatrix (Fin d)} (ha : A.IsHermitian) (U : FlagUnitary d) :
    deriv (fun s => TKBounds.sectorRead h A (flagCurve ha U s)) 0 ∈
      Set.Icc 0 (2 * gradientEnvelope h A U) := by
  rw [readSquare h ha,gradientEnvelopeSum]
  simp_rw [rotateEnergy ha]
  have hi := donationRowEnergy h (TKBounds.flagConjugate A U.val)
  exact ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => (hi i).1),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hi i).2) (by norm_num)⟩

end
end TrimmedKeyl487
