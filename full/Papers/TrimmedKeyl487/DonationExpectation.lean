import Papers.TrimmedKeyl487.KeylPairing

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

variable [NeZero d]

theorem donationExpectation (σ : CMatrix (ModelIndex h)) {B : CMatrix (Fin d)}
    (hb : B.IsHermitian) :
    (∫ U, TKBounds.sectorRead h B U * (σ * keylDensity h U).trace.re ∂TKBounds.flagHaar d) =
    (σ * modelGen h B).trace.re := by
  rw [keylPairing h σ (TKBounds.sectorReadContinuous h B),donationMean h hb]

end
end TrimmedKeyl487
