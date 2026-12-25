import Papers.TrimmedKeyl487.Cut

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

def movedBasis := (modelBasis h).submatrix (cutIndex h K).symm id

def splitBasis := modelBasis (shortCols h K) ⊗ₖ modelBasis (longCols h K)

def cartan := (splitBasis h K)ᴴ * movedBasis h K

theorem movedIso : (movedBasis h K)ᴴ * movedBasis h K = 1 := by
  rw [movedBasis,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  exact basisIso _

theorem splitIso : (splitBasis h K)ᴴ * splitBasis h K = 1 :=
  pairIso (basisIso _) (basisIso _)

theorem flagResolution (X : CMatrix (Fin d)) :
    (modelBasis h * (modelBasis h)ᴴ) *ᵥ flagAmplitude h X = flagAmplitude h X :=
  basisResolves (flagSpan h) (Submodule.subset_span (Set.mem_range_self _))

theorem movedResolution {x : FlagIndices h → ℂ} (hx : x ∈ flagSpan h) :
    (splitBasis h K * (splitBasis h K)ᴴ) *ᵥ (x ∘ (cutIndex h K).symm) =
      x ∘ (cutIndex h K).symm := by
  change x ∈ Submodule.span ℂ (Set.range (flagAmplitude h)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X,rfl⟩ := hx
    rw [cutFlag,splitBasis,conjTranspose_kronecker,← mul_kronecker_mul,pairAction,
      flagResolution,flagResolution]
  | zero =>
    change (splitBasis h K * (splitBasis h K)ᴴ) *ᵥ 0 = 0
    rw [mulVec_zero]
  | add x y _ _ hx hy =>
    change _ *ᵥ ((x ∘ _) + (y ∘ _)) = (x ∘ _) + (y ∘ _)
    rw [mulVec_add,hx,hy]
  | smul c x _ hx =>
    change _ *ᵥ (c • (x ∘ _)) = c • (x ∘ _)
    rw [mulVec_smul,hx]

theorem cartanImage : splitBasis h K * cartan h K = movedBasis h K := by
  rw [cartan,← Matrix.mul_assoc]
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec,mulVec_single_one]
  exact movedResolution h K (basisCol _ j)

theorem cartanIso : (cartan h K)ᴴ * cartan h K = 1 := by
  have he := movedIso h K
  rw [← cartanImage,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (splitBasis h K)ᴴ,
    splitIso,Matrix.one_mul] at he
  exact he

theorem movedAction (X : CMatrix (Fin d)) :
    (flagTensorAction (shortCols h K) X ⊗ₖ flagTensorAction (longCols h K) X) * movedBasis h K =
      movedBasis h K * modelAction h X := by
  rw [← cutAction,movedBasis,submatrix_mul_equiv,modelBasisAction]
  ext i j
  rfl

theorem splitAction (X : CMatrix (Fin d)) :
    (flagTensorAction (shortCols h K) X ⊗ₖ flagTensorAction (longCols h K) X) * splitBasis h K =
      splitBasis h K * (modelAction (shortCols h K) X ⊗ₖ modelAction (longCols h K) X) := by
  rw [splitBasis,← mul_kronecker_mul,modelBasisAction,modelBasisAction,mul_kronecker_mul]

theorem cartanIntertwine (X : CMatrix (Fin d)) :
    (modelAction (shortCols h K) X ⊗ₖ modelAction (longCols h K) X) * cartan h K =
      cartan h K * modelAction h X := by
  have he := movedAction h K X
  rw [← cartanImage,← Matrix.mul_assoc,splitAction,Matrix.mul_assoc,Matrix.mul_assoc] at he
  have he' := congrArg (fun W => (splitBasis h K)ᴴ * W) he
  simpa only [← Matrix.mul_assoc (splitBasis h K)ᴴ (splitBasis h K),splitIso,Matrix.one_mul] using he'

def modelFlag (X : CMatrix (Fin d)) := (modelBasis h)ᴴ *ᵥ flagAmplitude h X

theorem cartanFlag (X : CMatrix (Fin d)) :
    cartan h K *ᵥ modelFlag h X =
      pairVector (modelFlag (shortCols h K) X) (modelFlag (longCols h K) X) := by
  have he : movedBasis h K *ᵥ modelFlag h X = flagAmplitude h X ∘ (cutIndex h K).symm := by
    have ht := flagResolution h X
    rw [← mulVec_mulVec] at ht
    exact congrArg (fun v => v ∘ (cutIndex h K).symm) ht
  rw [cartan,← mulVec_mulVec,he,cutFlag,splitBasis,conjTranspose_kronecker,pairAction]
  rfl

end
end TrimmedKeyl487
