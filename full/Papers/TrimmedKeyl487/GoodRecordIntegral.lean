import Papers.TrimmedKeyl487.GoodRawIntegral

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d]

theorem goodRecordIntegral {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (hn : 0 < n)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hz : A.trace = 0) (t x : ℝ) :
    Integrable (goodRecordWeight A t x) (recordLaw hp n) ∧
      (∫ z, goodRecordWeight A t x z ∂recordLaw hp n) =
        ∑ a ∈ goodShapes d n x, goodShapeIntegral ρ a A t := by
  have hm := goodRecordMeasurable (n:=n) A t x
  have he : goodRecordWeight A t x ∘ fixEmpty (d:=d) (n:=n) = goodRecordWeight A t x :=
    funext (goodRecordFix A t x)
  rw [recordLaw,integrable_map_measure hm.aestronglyMeasurable fixMeasurable.aemeasurable,
    integral_map fixMeasurable.aemeasurable hm.aestronglyMeasurable,he]
  simpa only [goodRecordFix] using goodRawIntegral hp hn ha hz t x

theorem goodRecordBound {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (hn : 0 < n)
    {r : ℕ} (hr : ρ.rank ≤ r) {A : CMatrix (Fin d)}
    (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (hz : A.trace = 0)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) (x : ℝ) :
    (∫ z, goodRecordWeight A t x z ∂recordLaw hp n) ≤
      goodFactor d n r A t x * (ρ * exp (t • A)).trace.re ^ n :=
  (goodRecordIntegral hp hn ha hz t x).2.trans_le (goodShapeSum hp hr ha hb ht hh n x)

end
end TrimmedKeyl487
