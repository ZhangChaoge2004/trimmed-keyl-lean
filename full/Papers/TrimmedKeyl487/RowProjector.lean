import Papers.TrimmedKeyl487.RowFlag
import Papers.TrimmedKeyl487.RowSandwich

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} [NeZero d]

omit [NeZero d] in
theorem unitFlagPlane (h : Fin k → Fin (d+1)) (U : Rotation d) :
    isPlane 1 (vecMulVec (unitFlag h U) (star (unitFlag h U))) := by
  refine ⟨(posSemidef_vecMulVec_self_star _).isHermitian,?_,?_⟩
  · rw [vecMulVec_mul_vecMulVec,unitFlagLength,one_smul]
  · rw [trace_vecMulVec,dotProduct_comm,unitFlagLength,Complex.one_re,Nat.cast_one]

theorem rowFirstPlane (n : ℕ) (U : Rotation d) :
    isPlane 1 (repAction (rowLabel d n) (firstFlag U)) := by
  have hp := firstFlagPlane U
  refine ⟨(physicalPositive _ (planePSD hp)).isHermitian,?_,?_⟩
  · rw [repAction,← modelMul,hp.2.1]
  · rw [isPlaneSectorTrace _ hp,(rowMultiplicity d n).2,Complex.natCast_re]

theorem rowProjectorEq (n : ℕ) (U : Rotation d) :
    repAction (rowLabel d n) (firstFlag U) =
    vecMulVec (unitFlag (heights (rowLabel d n)) U) (star (unitFlag (heights (rowLabel d n)) U)) := by
  apply planeEqOfPair (rowFirstPlane n U) (unitFlagPlane _ _)
  rw [mul_vecMulVec,rowFlagFixed]
  exact (unitFlagPlane _ _).2.2

theorem rowTrimDensity (n : ℕ) {K : ℕ} (hk : 1 ≤ K) (U : Rotation d) :
    trimEffect (heights (rowLabel d n)) K U =
      (sectorDim (rowLabel d n) d : ℂ) • repAction (rowLabel d n) (firstFlag U) := by
  rw [rowUntrimmed n hk,keylDensity,rowProjectorEq,sectorDimFull]

end
end TrimmedKeyl487
