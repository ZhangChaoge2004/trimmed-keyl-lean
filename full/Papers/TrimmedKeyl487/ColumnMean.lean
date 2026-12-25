import Papers.TrimmedKeyl487.PlantedPair
import Papers.TrimmedKeyl487.FlowIdentity

open QIT Matrix MeasureTheory
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] rotationCompact
variable {m f r : ℕ} [NeZero f]

def columnValue (A : CMatrix (Fin f)) (i : Fin f) (W : Rotation f) :=
  ((W.valᴴ * A * W.val) i i).re

theorem columnIntegrable (A : CMatrix (Fin f)) (i : Fin f) :
    Integrable (columnValue A i) (rotations f) := by
  have hc : Continuous (fun W : Rotation f => W.valᴴ * A * W.val) :=
    (continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val
  have hh : Continuous (columnValue A i) :=
    Complex.continuous_re.comp ((TKBounds.flagEntryCLM i i).continuous.comp hc)
  exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem columnEqual (A : CMatrix (Fin f)) (i j : Fin f) :
    (∫ W, columnValue A i W ∂rotations f) = ∫ W, columnValue A j W ∂rotations f := by
  let σ := Equiv.swap i j
  have h := integral_mul_right_eq_self (μ := rotations f) (columnValue A i)
    (TKBounds.permFlagUnitary σ)
  refine h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun W => ?_))
  change ((star (W.val * TKBounds.permFlagMat σ) * A *
    (W.val * TKBounds.permFlagMat σ)) i i).re = _
  rw [TKBounds.permFlagConjugate,Matrix.submatrix_apply]
  simp only [σ,Equiv.swap_apply_left]
  rfl

omit [NeZero f] in
theorem columnTotal (A : CMatrix (Fin f)) (W : Rotation f) :
    (∑ i, columnValue A i W) = A.trace.re := by
  have hu : W.val * W.valᴴ = 1 := W.property.2
  have ht : (W.valᴴ * A * W.val).trace = A.trace := by
    rw [trace_mul_cycle,hu,Matrix.one_mul]
  simpa only [columnValue,Matrix.trace,diag_apply,Complex.re_sum] using congrArg Complex.re ht

theorem columnMean (A : CMatrix (Fin f)) (i : Fin f) :
    (∫ W, columnValue A i W ∂rotations f) = A.trace.re / f := by
  have he : (∑ j, ∫ W, columnValue A j W ∂rotations f) = A.trace.re := by
    rw [← integral_finsetSum _ (fun j _ => columnIntegrable A j)]
    simp only [columnTotal,integral_const,probReal_univ,one_smul]
  have hc : (∑ j, ∫ W, columnValue A j W ∂rotations f) =
      ∑ _j : Fin f, ∫ W, columnValue A i W ∂rotations f :=
    Finset.sum_congr rfl (fun j _ => columnEqual A j i)
  rw [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne f)),mul_comm]
  exact he

omit [NeZero f] in
theorem readColumns (k : r ≤ f) (A : CMatrix (Fin f)) (W : Rotation f) :
    (randomProjector k W * A).trace.re = ∑ i : Fin r, columnValue A (Fin.castLE k i) W := by
  rw [trace_mul_comm,randomProjectorDiag,rotatedRead,
    ← headScoreSum k (fun i => columnValue A i W),headScore]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem projectorMean (k : r ≤ f) (A : CMatrix (Fin f)) :
    (∫ W, (randomProjector k W * A).trace.re ∂rotations f) = r * (A.trace.re / f) := by
  simp only [readColumns]
  rw [integral_finsetSum _ (fun i _ => columnIntegrable A (Fin.castLE k i))]
  simp only [columnMean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end TrimmedKeyl487
