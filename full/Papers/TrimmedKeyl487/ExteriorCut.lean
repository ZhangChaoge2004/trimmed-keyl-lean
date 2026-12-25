import Papers.TrimmedKeyl487.DiagramSpectralBounds
import Papers.TrimmedKeyl487.ExteriorCyclic

open QIT QIT.TensorPower Matrix NormedSpace
open scoped Kronecker ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable (a : Diagram d n) (e : Slots (heights a) ≃ Fin n) (K : ℕ)

def exteriorCut := cartan (heights a) K * (modelEmbedding (heights a) e)ᴴ

theorem exteriorCutOnImage :
    exteriorCut a e K * modelEmbedding (heights a) e = cartan (heights a) K := by
  rw [exteriorCut,Matrix.mul_assoc,modelIso,Matrix.mul_one]

theorem exteriorCutOnUnit : exteriorCut a e K *ᵥ exteriorUnit a e =
    pairVector (unitFlag (shortCols (heights a) K) 1) (unitFlag (longCols (heights a) K) 1) := by
  rw [exteriorUnit,mulVec_mulVec,exteriorCutOnImage,cartanUnitFlag]

theorem exteriorCutGenerator {B : CMatrix (Fin d)} (hb : B.IsHermitian)
    {x : Word d n → ℂ} (hx : x ∈ LinearMap.range (modelEmbedding (heights a) e).mulVecLin) :
    exteriorCut a e K *ᵥ (copyGenerator B n *ᵥ x) =
      splitSum (modelGen (shortCols (heights a) K) B) (modelGen (longCols (heights a) K) B) *ᵥ
        (exteriorCut a e K *ᵥ x) := by
  obtain ⟨v,rfl⟩ := hx
  simp only [mulVecLin_apply,mulVec_mulVec]
  rw [generatorRestriction,← Matrix.mul_assoc,exteriorCutOnImage,
    cartanByDifferentiation _ _ hb]

end
end TrimmedKeyl487
