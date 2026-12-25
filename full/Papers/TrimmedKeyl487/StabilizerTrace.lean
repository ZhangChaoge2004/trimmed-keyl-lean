import Papers.TrimmedKeyl487.StabilizerProjector

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem stabilizerDiagonal {W : FlagUnitary d} (hw : W ∈ rowStabilizer h)
    (c : Fin d → ℂ) (hc : ∀ i j, TKBounds.rowsOfColumns h i = TKBounds.rowsOfColumns h j →
      c i = c j) : W.val * diagonal c * W.valᴴ = diagonal c := by
  rw [stabilizerCommute h hw c hc,Matrix.mul_assoc,
    show W.val * W.valᴴ = 1 from (Unitary.mem_iff.mp W.property).2,Matrix.mul_one]

theorem stabilizerTrace {W : FlagUnitary d} (hw : W ∈ rowStabilizer h)
    (i : Fin d) (A : CMatrix (Fin d)) :
    ∑ j ∈ TKBounds.flagRowClass (TKBounds.rowsOfColumns h) i, (W.valᴴ*A*W.val) j j =
    ∑ j ∈ TKBounds.flagRowClass (TKBounds.rowsOfColumns h) i, A j j := by
  let c := fun j => if TKBounds.rowsOfColumns h j = TKBounds.rowsOfColumns h i then
    (1:ℂ) else 0
  have hc := stabilizerDiagonal h hw c (by intro a b he; simp [c,he])
  have ht (X : CMatrix (Fin d)) :
      ∑ j ∈ TKBounds.flagRowClass (TKBounds.rowsOfColumns h) i, X j j =
      (diagonal c * X).trace := by
    simp [trace,diag_apply,diagonal_mul,c,TKBounds.flagRowClass,Finset.sum_filter]
  rw [ht,ht,← Matrix.mul_assoc,trace_mul_comm _ W.val,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hc]

end
end TrimmedKeyl487
