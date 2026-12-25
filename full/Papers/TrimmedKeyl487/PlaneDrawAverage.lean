import Papers.TrimmedKeyl487.PlaneKet

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ComplexInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

omit [NeZero d] in
theorem planeDrawAverage (a : Diagram d n) (J : Matrix (Fin d) (Fin b) ℂ) :
    (∫ W, repAction a (planeDraw J W) ∂rotations b) =
      ((sectorDim a 1 : ℂ)/(sectorDim a b : ℂ)) • repAction a (J * Jᴴ) := by
  simp_rw [planeDrawAsFrame]
  exact nestedAverage a J (frameIso _)

theorem rowDrawAverage (n : ℕ) (J : Matrix (Fin d) (Fin b) ℂ) :
    (∫ W, repAction (rowLabel d n) (planeDraw J W) ∂rotations b) =
      (sectorDim (rowLabel d n) b : ℂ)⁻¹ • repAction (rowLabel d n) (J * Jᴴ) := by
  rw [planeDrawAverage,(rowMultiplicity d n).2,Nat.cast_one,one_div]

end
end TrimmedKeyl487
