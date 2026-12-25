import Papers.TrimmedKeyl487.GoodShapeSum
import Papers.TrimmedKeyl487.Success

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
def goodRecordWeight (A : CMatrix (Fin d)) (t x : ℝ) : Outcome d n → ℝ :=
  {z : Outcome d n | (jCount z : ℝ) ≤ n*x/4}.indicator
    (fun z => Real.exp (n*t*(decoder z * A).trace.re))

theorem goodRecordFix (A : CMatrix (Fin d)) (t x : ℝ) (z : Outcome d n) :
    goodRecordWeight A t x (fixEmpty z) = goodRecordWeight A t x z := by
  simp [goodRecordWeight,Set.indicator,fixCount,fixDecoder]

theorem goodRecordMeasurable (A : CMatrix (Fin d)) (t x : ℝ) :
    Measurable (goodRecordWeight (n:=n) A t x) := by
  have hc : Continuous (fun B : CMatrix (Fin d) => (B * A).trace.re) := by
    unfold Matrix.trace
    fun_prop
  exact (Real.continuous_exp.measurable.comp
    ((hc.measurable.comp decoderMeasurable).const_mul ((n:ℝ)*t))).indicator
      (measurableSet_le ((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp countMeasurable) measurable_const)

theorem goodRecordSlice (hn : 0 < n) {A : CMatrix (Fin d)} (ha : A.IsHermitian)
    (hz : A.trace = 0) (a : Diagram d n) (t x : ℝ) (U : FlagUnitary d) :
    goodRecordWeight A t x (a,U) =
    if (discarded (heights a) (cutoff d n) : ℝ) ≤ n*x/4 then
      flowWeight (shortCols (heights a) (cutoff d n)) A t U else 0 := by
  unfold goodRecordWeight Set.indicator
  simp only [Set.mem_ofPred_eq,jCount,decoder,reportTraceless _ _ _ _ ha hz]
  split
  · rw [flowWeight]
    congr 1
    field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']
  · rfl

end
end TrimmedKeyl487
