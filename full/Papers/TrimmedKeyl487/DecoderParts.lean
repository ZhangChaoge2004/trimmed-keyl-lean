import Papers.TrimmedKeyl487.ProjectedEffect

open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {H : ℕ}

theorem totalProject (E : POVM (Fin H) I) (P : CMatrix I) :
    ∑ i, (E.effects i * P).trace.re = P.trace.re := by
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,E.sum_eq_one,Matrix.one_mul]

theorem lengthsTotal (E : POVM (Fin H) I) (v : Fin H → PureVector I) :
    ∑ i, effectLength (E.effects i) (v i).amp ^ 2 =
      ∑ i, ((v i).state.matrix * E.effects i).trace.re := by
  apply Finset.sum_congr rfl
  intro i _
  rw [effectLengthSq (E.pos i),PureVector.state_matrix]

theorem lengthsRetained (E : POVM (Fin H) I) (v : Fin H → PureVector I)
    {P : CMatrix I} (hs : Pᴴ = P) (hi : P * P = P) :
    ∑ i, effectLength (E.effects i) (P *ᵥ (v i).amp) ^ 2 ≤
      ∑ i, (E.effects i * P).trace.re :=
  Finset.sum_le_sum fun i _ => projectedLength (v i) (E.pos i) hs hi

theorem lengthsLost (E : POVM (Fin H) I) (v : Fin H → PureVector I)
    {P : CMatrix I} (hl : ∀ i, ‖WithLp.toLp 2 ((1-P) *ᵥ (v i).amp)‖^2 ≤ 1/100) :
    ∑ i, effectLength (E.effects i) ((1-P) *ᵥ (v i).amp) ^ 2 ≤ (H:ℝ) / 100 := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (effectLengthBound E i _).trans (hl i))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end TrimmedKeyl487
