import Papers.TrimmedKeyl487.ModelGeneratorOrder

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d]

theorem diagramSpectralBounds (a : Diagram d n) (K : ℕ)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    let l := longCols (heights a) K
    let J := (discarded (heights a) K : ℝ)
    (-J) • (1 : CMatrix (ModelIndex l)) ≤ modelGen l A ∧
    modelGen l A ≤ J • (1 : CMatrix (ModelIndex l)) ∧
    0 ≤ modelGen l (A*A) ∧ 0 ≤ repGenerator a (A*A) ∧
    repGenerator a (A*A) ≤ (n:ℝ) • (1 : CMatrix (RepIndex a)) := by
  have h := modelGeneratorOrder (longCols (heights a) K) ha hn
  have hf := (modelGeneratorOrder (heights a) ha hn).2.2
  rw [heightsSum] at hf
  have he : repGenerator a (A*A) = modelGen (heights a) (A*A) :=
    modelGeneratorWires _ (diagramOrder a) _
  rw [he]
  exact ⟨h.1,h.2.1,h.2.2.1,hf.1,hf.2⟩

theorem diagramGeneratorCommute (a : Diagram d n) {A B : CMatrix (Fin d)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : Commute A B) :
    Commute (repGenerator a A) (repGenerator a B) := by
  have he (X) : repGenerator a X = modelGen (heights a) X := modelGeneratorWires _ (diagramOrder a) _
  rw [he,he]
  exact modelGenCommute _ ha hb hc

end
end TrimmedKeyl487
