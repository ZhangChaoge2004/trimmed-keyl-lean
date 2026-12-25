import Papers.TrimmedKeyl487.GoodRecordWeight

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d]

theorem goodRawIntegral {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (hn : 0 < n)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hz : A.trace = 0) (t x : ℝ) :
    Integrable (goodRecordWeight A t x) (rawLaw hp n) ∧
      (∫ z, goodRecordWeight A t x z ∂rawLaw hp n) =
        ∑ a ∈ goodShapes d n x, goodShapeIntegral ρ a A t := by
  have hc (a : Diagram d n) : Continuous (fun U => goodRecordWeight A t x (a,U)) := by
    simp_rw [goodRecordSlice hn ha hz]
    by_cases hg : (discarded (heights a) (cutoff d n) : ℝ) ≤ n*x/4
    · simp only [ite_eq_left hg]
      exact flowWeightContinuous _ _ _
    · simp only [ite_eq_right hg]
      exact continuous_const
  obtain ⟨hi,he⟩ := TKBounds.cartanJointIntegral (fun a : Diagram d n => diagramBlock hp a)
    (cutoff d n) (goodRecordWeight A t x) hc
  refine ⟨hi,he.trans ?_⟩
  rw [goodShapes,Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [goodRecordSlice hn ha hz,diagramDensity hp]
  by_cases hg : (discarded (heights a) (cutoff d n) : ℝ) ≤ n*x/4 <;>
    simp [hg,goodShapeIntegral]

end
end TrimmedKeyl487
