import Papers.TrimmedKeyl487.LogCostSharp
import Papers.TrimmedKeyl487.DonationOperatorMGF
import Papers.TrimmedKeyl487.UpperAssembly

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem retainedTraceOrder {ι : Type} [Fintype ι] [DecidableEq ι] {σ X Y : CMatrix ι}
    (hp : σ.PosSemidef) (h : X ≤ Y) : (σ * X).trace.re ≤ (σ * Y).trace.re := by
  have hd := TKBounds.cartanPositiveTrace σ (Y-X) hp
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  rwa [Matrix.mul_sub,trace_sub,Complex.sub_re,sub_nonneg] at hd

theorem retainedExpPositive (h : Fin k → Fin (d+1)) {A : CMatrix (Fin d)}
    (ha : A.IsHermitian) (t : ℝ) : (exp (flowExponent h A t)).PosSemidef := by
  simpa only [one_smul] using TKBounds.cartanExpPositive _
    (show star (flowExponent h A t) = flowExponent h A t from (flowExponentStar h ha t).eq) 1

theorem retainedShiftBound (h : Fin k → Fin (d+1)) {q : ℕ} (hq : rowCount h ≤ q)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    flowShift h A * TKBounds.sectorEta t ≤ q * (A*A).trace.re * t^2 := by
  have hx := Matrix.posSemidef_conjTranspose_mul_self A
  rw [ha.eq] at hx
  have hf := (Complex.nonneg_iff.mp hx.trace_nonneg).1
  have hu := logCostSeriesQuadratic ht hh
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hf)
    (hu.1.trans hu.2) (TKBounds.sectorEtaSmall ht hh).1 (mul_nonneg (by positivity) hf)

end
end TrimmedKeyl487
