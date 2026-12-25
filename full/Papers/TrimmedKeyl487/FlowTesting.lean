import Papers.TrimmedKeyl487.FlowZero

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

open TKBounds (sectorQuadratic sectorQuadraticDot sectorQuadraticSub)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def testQuadratic (x : ι → ℂ) : CMatrix ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := sectorQuadratic x
      map_add' := TKBounds.sectorQuadraticAdd x
      map_smul' := fun r A => TKBounds.sectorQuadraticScale x r A }

omit [DecidableEq ι] in
theorem testQuadraticMono (x : ι → ℂ) : Monotone (testQuadratic x) := by
  intro A B hab
  have hp := (Matrix.le_iff.mp hab).dotProduct_mulVec_nonneg x
  change sectorQuadratic x A ≤ sectorQuadratic x B
  rw [← sub_nonneg,← sectorQuadraticSub,sectorQuadraticDot]
  exact (Complex.nonneg_iff.mp hp).1

omit [DecidableEq ι] in
theorem quadraticDeterminesOrder {A B : CMatrix ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hq : ∀ x, testQuadratic x A ≤ testQuadratic x B) : A ≤ B := by
  have hh := hb.sub ha
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro x
  apply Complex.nonneg_iff.mpr
  constructor
  · change 0 ≤ (dotProduct (star x) ((B-A).mulVec x)).re
    rw [← sectorQuadraticDot,sectorQuadraticSub]
    exact sub_nonneg.mpr (hq x)
  · have he := congrArg Complex.im (hh.star_dotProduct_mulVec_comm x x)
    change -(dotProduct (star x) ((B-A).mulVec x)).im =
      (dotProduct (star x) ((B-A).mulVec x)).im at he
    linarith only [he]

end
end TrimmedKeyl487
