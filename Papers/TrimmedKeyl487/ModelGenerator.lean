import Papers.TrimmedKeyl487.Core
import Papers.TrimmedKeyl487.Unitary
import Papers.TrimmedKeyl487.CartanOrder

open QIT QIT.TensorPower Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

theorem cyclicIsModel : TKBounds.flagCyclicSpace h = flagSpan h := (flagOrbitEq h).symm

theorem cyclicDimension : Module.finrank ℂ (TKBounds.flagCyclicSpace h) =
    Fintype.card (ModelIndex h) := by
  unfold ModelIndex
  rw [cyclicIsModel,Fintype.card_fin]
  let e := (WithLp.linearEquiv 2 ℂ (FlagIndices h → ℂ)).submoduleMap (euclideanPart (flagSpan h))
  have he : (euclideanPart (flagSpan h)).map (WithLp.linearEquiv 2 ℂ (FlagIndices h → ℂ)).toLinearMap =
      flagSpan h := Submodule.map_comap_eq_of_surjective
        (WithLp.linearEquiv 2 ℂ (FlagIndices h → ℂ)).surjective _
  exact (congrArg (fun L : Submodule ℂ (FlagIndices h → ℂ) => Module.finrank ℂ L) he).symm.trans
    e.finrank_eq.symm

def modelGen (A : CMatrix (Fin d)) : CMatrix (ModelIndex h) :=
  (modelBasis h)ᴴ * TKBounds.sectorGenerator h A * modelBasis h

theorem modelGenStar {A : CMatrix (Fin d)} (ha : A.IsHermitian) :
    (modelGen h A).IsHermitian := by
  rw [Matrix.IsHermitian,modelGen,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,TKBounds.sectorGeneratorSelfAdjoint h A ha,Matrix.mul_assoc]

theorem genOnBasis [NeZero d] {A : CMatrix (Fin d)} (ha : A.IsHermitian) :
    TKBounds.sectorGenerator h A * modelBasis h = modelBasis h * modelGen h A := by
  apply basisIntertwine
  intro x hx
  rw [← cyclicIsModel] at hx ⊢
  exact TKBounds.sectorGeneratorPreserves h A ha x hx

theorem modelGenProduct [NeZero d] {A B : CMatrix (Fin d)} (hb : B.IsHermitian) :
    modelGen h A * modelGen h B =
      (modelBasis h)ᴴ * (TKBounds.sectorGenerator h A * TKBounds.sectorGenerator h B) *
       modelBasis h := by
  rw [Matrix.mul_assoc _ _ (modelBasis h),Matrix.mul_assoc (TKBounds.sectorGenerator h A),genOnBasis h hb]
  simp only [modelGen,Matrix.mul_assoc]

theorem modelGenCommute [NeZero d] {A B : CMatrix (Fin d)} (ha : A.IsHermitian)
    (hb : B.IsHermitian) (hc : Commute A B) : Commute (modelGen h A) (modelGen h B) := by
  change modelGen h A * modelGen h B = modelGen h B * modelGen h A
  rw [modelGenProduct h hb,modelGenProduct h ha,(TKBounds.sectorGeneratorsCommute h A B hc).eq]

def splitSum {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (A : CMatrix ι) (B : CMatrix κ) :=
  A ⊗ₖ (1 : CMatrix κ) + (1 : CMatrix ι) ⊗ₖ B

theorem cutGenerator (A : CMatrix (Fin d)) :
    (TKBounds.sectorGenerator h A).submatrix (cutIndex h K).symm (cutIndex h K).symm =
      splitSum (TKBounds.sectorGenerator (shortCols h K) A)
        (TKBounds.sectorGenerator (longCols h K) A) :=
  TKBounds.cartanGeneratorIntertwining h (cutOrder h K) A

theorem cutGeneratorAction [NeZero d] {A : CMatrix (Fin d)} (ha : A.IsHermitian) :
    splitSum (TKBounds.sectorGenerator (shortCols h K) A)
      (TKBounds.sectorGenerator (longCols h K) A) * movedBasis h K =
        movedBasis h K * modelGen h A := by
  rw [← cutGenerator,movedBasis,submatrix_mul_equiv,genOnBasis h ha]
  ext i j
  rfl

theorem splitGeneratorAction [NeZero d] {A : CMatrix (Fin d)} (ha : A.IsHermitian) :
    splitSum (TKBounds.sectorGenerator (shortCols h K) A)
      (TKBounds.sectorGenerator (longCols h K) A) * splitBasis h K =
    splitBasis h K * splitSum (modelGen (shortCols h K) A) (modelGen (longCols h K) A) := by
  rw [splitSum,splitSum,splitBasis,Matrix.add_mul,Matrix.mul_add]
  simp only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,genOnBasis _ ha]

theorem cartanGenerator [NeZero d] {A : CMatrix (Fin d)} (ha : A.IsHermitian) :
    splitSum (modelGen (shortCols h K) A) (modelGen (longCols h K) A) * cartan h K =
      cartan h K * modelGen h A := by
  have he := cutGeneratorAction h K ha
  rw [← cartanImage,← Matrix.mul_assoc,splitGeneratorAction _ _ ha,Matrix.mul_assoc,
    Matrix.mul_assoc] at he
  have ht := congrArg (fun X => (splitBasis h K)ᴴ * X) he
  simpa only [← Matrix.mul_assoc (splitBasis h K)ᴴ (splitBasis h K),splitIso,Matrix.one_mul] using ht

end
end TrimmedKeyl487
