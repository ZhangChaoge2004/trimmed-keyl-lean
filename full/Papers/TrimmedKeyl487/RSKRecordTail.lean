import Papers.TrimmedKeyl487.HalfQueryTails
import Papers.TrimmedKeyl487.RSKPhysicalTail

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] {ρ A : CMatrix (Fin d)} {r : ℕ} {x ε F : ℝ}

theorem rskRecordLoss (hp : ρ.PosSemidef) (n v : ℕ) :
    (recordLaw hp n).real {z | v ≤ jCount z} = lossMass ρ n (cutoff d n) v := by
  have hs : MeasurableSet {z : Outcome d n | v ≤ jCount z} :=
    measurableSet_le measurable_const countMeasurable
  rw [recordLaw,map_measureReal_apply fixMeasurable hs]
  exact rawTail hp n v

theorem rskRecordTail (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) (n v : ℕ) (hv : 0 < v) :
    (recordLaw hp n).real {z | v ≤ jCount z} < (4/7 : ℝ) * (1/8 : ℝ)^v := by
  rw [rskRecordLoss]
  exact rskPhysicalTailStrict hp hρ n v hv

theorem rskRecordPower (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) (n v : ℕ) :
    (recordLaw hp n).real {z | v ≤ jCount z} ≤ (1/8 : ℝ)^v := by
  by_cases hv : v = 0
  · rw [rskRecordLoss,hv,lossMassTotal hρ,pow_zero]
  · exact (rskRecordTail hp hρ n v (Nat.pos_of_ne_zero hv)).le.trans (rskTailConstant _)

end
end TrimmedKeyl487
