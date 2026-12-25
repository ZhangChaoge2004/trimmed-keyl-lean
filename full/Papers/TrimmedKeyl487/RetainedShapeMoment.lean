import Papers.TrimmedKeyl487.RetainedExponential

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d]

theorem retainedShapeMoment {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef)
    {r : ℕ} (hr : ρ.rank ≤ r) (a : Diagram d n) (hw : physicalWeight a ρ ≠ 0)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    let K := cutoff d n
    let h := heights a
    let σ := multiplicity a • repAction a ρ
    (∫ U, flowWeight (shortCols h K) A t U * trimDensity h K σ U ∂TKBounds.flagHaar d) ≤
      Real.exp ((min K r : ℕ) * (A*A).trace.re * t^2) *
        (cutEffect h K (exp (flowExponent (shortCols h K) A t)) * σ).trace.re := by
  have hσ := blockStatePSD (jointBlocks d n) a hp
  rw [jointState] at hσ
  exact retainedMixedMoment _ _ (physicalShapeBound a ρ hr hw).2 hσ ha hn ht hh

end
end TrimmedKeyl487
