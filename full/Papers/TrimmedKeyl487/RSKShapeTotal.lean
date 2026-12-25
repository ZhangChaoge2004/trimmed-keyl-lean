import Papers.TrimmedKeyl487.RSKImageTrace

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskShapeSum (p : Fin d → ℝ) (hn : ∑ i, p i = 1) (n : ℕ) :
    (∑ a : Diagram d n, rskProb p (fun w => rskDiagram w = a)) = 1 := by
  unfold rskProb
  rw [Finset.sum_comm,← rskWeightTotal (ι := Fin n) p hn]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (rskDiagram w)]
  · simp
  · intro a _ h
    simp [h.symm]
  · simp

theorem rskDiagTraceOne (p : Fin d → ℝ) (hn : ∑ i, p i = 1) : (diagState p).trace = 1 := by
  rw [diagState,Matrix.trace_diagonal,← Complex.ofReal_sum,hn,Complex.ofReal_one]

theorem rskDiagonalSum (p : Fin d → ℝ) (hn : ∑ i, p i = 1) (n : ℕ) :
    (∑ a : Diagram d n, (physicalWeight a (diagState p)).re) = 1 := by
  rw [← Complex.re_sum,physicalNormalization n (rskDiagTraceOne p hn),Complex.one_re]

end TrimmedKeyl487
