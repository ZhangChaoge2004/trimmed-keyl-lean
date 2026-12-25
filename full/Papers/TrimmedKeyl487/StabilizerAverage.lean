import Papers.TrimmedKeyl487.StabilizerMarginal

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

attribute [local instance] stabilizerMeas stabilizerCompact stabilizerBorel stabilizerProb
  stabilizerHaarMeasure stabilizerRight
variable [NeZero d]

omit [NeZero d] in
theorem stabilizerContinuous (X : CMatrix (Fin d)) (i : Fin d) :
    Continuous (fun W : rowStabilizer h => TKBounds.flagConjugate X W.val.val i i) := by
  have hw : Continuous (fun W : rowStabilizer h => W.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (TKBounds.flagEntryCLM i i).continuous.comp ((hw.star.mul continuous_const).mul hw)

theorem stabilizerAverage (X : CMatrix (Fin d)) (i : Fin d) :
    (∫ W : rowStabilizer h, TKBounds.flagConjugate X W.val.val i i ∂stabilizerHaar h) =
    TKBounds.classAverage (TKBounds.rowsOfColumns h) (fun j => X j j) i := by
  let S := TKBounds.flagRowClass (TKBounds.rowsOfColumns h) i
  let f := fun (j : Fin d) (W : rowStabilizer h) => TKBounds.flagConjugate X W.val.val j j
  have hi : 0 < S.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hu (W : rowStabilizer h) : ∑ j ∈ S, f j W = ∑ j ∈ S, X j j :=
    stabilizerTrace h W.property i X
  apply (eq_div_iff (show (S.card:ℂ) ≠ 0 by exact_mod_cast hi.ne')).mpr
  calc
    _ = ∑ _j ∈ S, ∫ W, f i W ∂stabilizerHaar h := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ = ∑ j ∈ S, ∫ W, f j W ∂stabilizerHaar h := by
      apply Finset.sum_congr rfl
      intro j hj
      exact stabilizerMarginal h X i j (Finset.mem_filter.mp hj).2.symm
    _ = ∫ W, ∑ j ∈ S, f j W ∂stabilizerHaar h := by
      exact (integral_finsetSum S fun j _ =>
        (stabilizerContinuous h X j).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).symm
    _ = _ := by simp only [hu,integral_const,probReal_univ,one_smul]; rfl

end
end TrimmedKeyl487
