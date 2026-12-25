import Papers.TrimmedKeyl487.StabilizerHaar

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

attribute [local instance] stabilizerMeas stabilizerCompact stabilizerBorel stabilizerProb
  stabilizerHaarMeasure stabilizerRight
variable [NeZero d]

theorem stabilizerMarginal (X : CMatrix (Fin d)) (i j : Fin d)
    (he : TKBounds.rowsOfColumns h i = TKBounds.rowsOfColumns h j) :
    (∫ W : rowStabilizer h, TKBounds.flagConjugate X W.val.val i i ∂stabilizerHaar h) =
    ∫ W : rowStabilizer h, TKBounds.flagConjugate X W.val.val j j ∂stabilizerHaar h := by
  let σ := Equiv.swap i j
  have hs (r) : TKBounds.rowsOfColumns h (σ r) = TKBounds.rowsOfColumns h r := by
    by_cases hr : r = i
    · subst r; simpa [σ] using he.symm
    by_cases hr' : r = j
    · subst r; simpa [σ] using he
    simp [σ,Equiv.swap_apply_of_ne_of_ne hr hr']
  let V : rowStabilizer h := ⟨TKBounds.permFlagUnitary σ,stabilizerPermutation h σ hs⟩
  have ha := integral_mul_right_eq_self (μ:=stabilizerHaar h)
    (fun W : rowStabilizer h => TKBounds.flagConjugate X W.val.val i i) V
  refine ha.symm.trans (integral_congr_ae (.of_forall fun W => ?_))
  change (star (W.val.val * TKBounds.permFlagMat σ) * X *
    (W.val.val * TKBounds.permFlagMat σ)) i i = _
  rw [TKBounds.permFlagConjugate]
  simp [σ,TKBounds.flagConjugate]

end
end TrimmedKeyl487
