import Papers.TrimmedKeyl487.GoodShapeFactor

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d]

def goodShapeIntegral (ρ : CMatrix (Fin d)) (a : Diagram d n)
    (A : CMatrix (Fin d)) (t : ℝ) :=
  ∫ U, flowWeight (shortCols (heights a) (cutoff d n)) A t U *
    trimDensity (heights a) (cutoff d n) (blockState (jointBlocks d n) a ρ) U ∂TKBounds.flagHaar d

theorem goodShapeIntegralLe {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef)
    {r : ℕ} (hr : ρ.rank ≤ r) {a : Diagram d n} {x : ℝ} (hg : a ∈ goodShapes d n x)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    goodShapeIntegral ρ a A t ≤ goodFactor d n r A t x *
      (exp (t • repGenerator a A) * blockState (jointBlocks d n) a ρ).trace.re := by
  by_cases hw : physicalWeight a ρ = 0
  · have hz : blockState (jointBlocks d n) a ρ = 0 := by
      rw [jointState,(physicalWeightZero a hp).mp hw,smul_zero]
    simp [goodShapeIntegral,hz,trimDensity]
  have hb := shapeIntegralBound (heights a) (cutoff d n) (physicalShapeBound a ρ hr hw).2
    (blockStatePSD (jointBlocks d n) a hp) ha hn ht hh
  have hm : repGenerator a A = modelGen (heights a) A :=
    modelGeneratorWires (heights a) (diagramOrder a) A
  rw [heightsSum,← hm] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (goodShapeFactor ht hg r A)
    (goodTraceNonneg hp a ha t))

end
end TrimmedKeyl487
