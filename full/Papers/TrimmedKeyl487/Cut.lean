import Papers.TrimmedKeyl487.Model

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

/-- 保留后段，随后放入前段。每段内部按原列序排列。 -/
def cutOrder : Fin (k - rowAt h K) ⊕ Fin (rowAt h K) ≃ Fin k :=
  (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (rowAtBound h K))))

theorem cutLeft (i : Fin (k - rowAt h K)) :
    h (cutOrder h K (.inl i)) = shortCols h K i := rfl

theorem cutRight (i : Fin (rowAt h K)) :
    h (cutOrder h K (.inr i)) = longCols h K i := rfl

def cutIndex : FlagIndices h ≃ FlagIndices (shortCols h K) × FlagIndices (longCols h K) :=
  ((Equiv.piCongrLeft (fun b => Fin (h b).val → Fin d) (cutOrder h K)).symm).trans
    (Equiv.sumPiEquivProdPi (fun b => Fin (h (cutOrder h K b)).val → Fin d))

theorem cutShort (I : FlagIndices h) (i : Fin (k - rowAt h K)) :
    (cutIndex h K I).1 i = I (cutOrder h K (.inl i)) := by
  rfl

theorem cutLong (I : FlagIndices h) (i : Fin (rowAt h K)) :
    (cutIndex h K I).2 i = I (cutOrder h K (.inr i)) := by
  rfl

theorem cutProduct (f : Fin k → ℂ) :
    (∏ i, f i) = (∏ i, f (cutOrder h K (.inl i))) * ∏ j, f (cutOrder h K (.inr j)) := by
  rw [← (cutOrder h K).prod_comp f,Fintype.prod_sum_type]

def pairVector {ι κ : Type} (x : ι → ℂ) (y : κ → ℂ) (p : ι × κ) := x p.1 * y p.2

theorem cutFlag (X : CMatrix (Fin d)) :
    flagAmplitude h X ∘ (cutIndex h K).symm =
    pairVector (flagAmplitude (shortCols h K) X) (flagAmplitude (longCols h K) X) := by
  funext p
  obtain ⟨I,rfl⟩ := (cutIndex h K).surjective p
  simp only [Function.comp_apply,Equiv.symm_apply_apply,pairVector,flagAmplitude,cutShort,cutLong]
  exact cutProduct h K _

theorem cutAction (X : CMatrix (Fin d)) :
    (flagTensorAction h X).submatrix (cutIndex h K).symm (cutIndex h K).symm =
    flagTensorAction (shortCols h K) X ⊗ₖ flagTensorAction (longCols h K) X := by
  ext p q
  obtain ⟨I,rfl⟩ := (cutIndex h K).surjective p
  obtain ⟨J,rfl⟩ := (cutIndex h K).surjective q
  simp only [submatrix_apply,Equiv.symm_apply_apply,kroneckerMap_apply,flagTensorAction,
    cutShort,cutLong]
  exact cutProduct h K _

theorem pairAction {ι κ α β : Type} [Fintype α] [Fintype β]
    (A : Matrix ι α ℂ) (B : Matrix κ β ℂ) (x : α → ℂ) (y : β → ℂ) :
    (A ⊗ₖ B) *ᵥ pairVector x y = pairVector (A *ᵥ x) (B *ᵥ y) := by
  funext p
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,pairVector,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pairIso {ι κ α β : Type} [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]
    {A : Matrix ι α ℂ} {B : Matrix κ β ℂ} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,ha,hb,one_kronecker_one]

end
end TrimmedKeyl487
