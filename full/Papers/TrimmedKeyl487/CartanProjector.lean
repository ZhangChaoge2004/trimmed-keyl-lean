import Papers.TrimmedKeyl487.ShortDimension
import Papers.TrimmedKeyl487.Retained

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k K : ℕ} {h : Fin k → Fin (d+1)}

theorem pairProjector {ι κ : Type} (x : ι → ℂ) (y : κ → ℂ) :
    vecMulVec x (star x) ⊗ₖ vecMulVec y (star y) =
      vecMulVec (pairVector x y) (star (pairVector x y)) := by
  ext i j
  simp only [kroneckerMap_apply,vecMulVec_apply,pairVector,Pi.star_apply,star_mul]
  ring

theorem cartanProjector (hz : rowAt h K = 0) (U : FlagUnitary d) :
    cutEffect h K (vecMulVec (unitFlag (shortCols h K) U) (star (unitFlag (shortCols h K) U))) =
      vecMulVec (unitFlag h U) (star (unitFlag h U)) := by
  rw [cutEffect,← emptyUnitProjector (h:=longCols h K) hz U,pairProjector,
    ← cartanUnitFlag h K U,mul_vecMulVec,vecMulVec_mul,mulVec_mulVec,cartanIso,one_mulVec]
  have he := star_mulVec (cartan h K)ᴴ (cartan h K *ᵥ unitFlag h U)
  rw [mulVec_mulVec,cartanIso,one_mulVec,conjTranspose_conjTranspose] at he
  rw [← he]

end
end TrimmedKeyl487
