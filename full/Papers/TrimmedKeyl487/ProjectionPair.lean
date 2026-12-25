import Papers.TrimmedKeyl487.ProjectionRank

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k M N r : ℕ} {P : CMatrix (Fin d)}

theorem planeRankBound (hp : isPlane k P) : k ≤ d :=
  ((projectionPlane hp.1 hp.2.1).mp hp).symm.le.trans P.rank_le_width

theorem projectionComplement (hp : isPlane k P) : isPlane (d-k) (1-P) := by
  refine ⟨?_,(show IsIdempotentElem P from hp.2.1).one_sub,?_⟩
  · rw [IsHermitian,conjTranspose_sub,conjTranspose_one,hp.1.eq]
  rw [trace_sub,Complex.sub_re,hp.2.2,trace_one,Fintype.card_fin,Complex.natCast_re,
    Nat.cast_sub (planeRankBound hp)]

theorem complementBudget [NeZero d] (hk : k ≤ d) :
    (↑(d-k:ℕ):ℝ)*(1-(↑(d-k:ℕ):ℝ)/d) = (k:ℝ)*(1-k/(d:ℝ)) := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [Nat.cast_sub hk]
  field_simp
  ring

theorem complementRead (A : CMatrix (Fin d)) {ρ : CMatrix (Fin d)} (ht : ρ.trace = 1) :
    (ρ*(1-A)).trace.re = 1-(ρ*A).trace.re := by
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,ht,Complex.one_re]

end
end TrimmedKeyl487
