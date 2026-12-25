import Papers.TrimmedKeyl487.BlockPolar

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {f : ℕ}

def halfSplit (f : ℕ) : Fin f ⊕ Fin f ≃ Fin (2*f) :=
  finSumFinEquiv.trans (finCongr (two_mul f).symm)

def splitBlocks (X : CMatrix (Fin (2*f))) := X.submatrix (halfSplit f) (halfSplit f)

def crossBlock (X : CMatrix (Fin (2*f))) := (splitBlocks X).toBlocks₁₂

def polarBlock (U : Rotation f) : CMatrix (Fin f ⊕ Fin f) :=
  fromBlocks 1 U.val U.valᴴ 1

def polarTest (U : Rotation f) : CMatrix (Fin (2*f)) :=
  (1/2 : ℝ) • (polarBlock U).submatrix (halfSplit f).symm (halfSplit f).symm

theorem sumTrace (A B C D : CMatrix (Fin f)) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace,Fintype.sum_sum_type]

theorem permutedTrace {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A : CMatrix κ) :
    (A.submatrix e e).trace = A.trace := Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem polarBlockHermitian (U : Rotation f) : (polarBlock U)ᴴ = polarBlock U := by
  simp only [polarBlock,fromBlocks_conjTranspose,conjTranspose_one,conjTranspose_conjTranspose]

theorem polarBlockSquare (U : Rotation f) :
    polarBlock U * polarBlock U = polarBlock U + polarBlock U := by
  have hu : U.val * U.valᴴ = 1 := U.property.2
  simp only [polarBlock,fromBlocks_multiply,fromBlocks_add,Matrix.one_mul,Matrix.mul_one,hu,
    rotationIso]

theorem polarTestPlane (U : Rotation f) : isPlane f (polarTest U) := by
  refine ⟨?_,?_,?_⟩
  · simp only [IsHermitian,polarTest,conjTranspose_smul,star_trivial,
      conjTranspose_submatrix,polarBlockHermitian]
  · rw [polarTest,Matrix.smul_mul,Matrix.mul_smul,submatrix_mul_equiv,polarBlockSquare,
      submatrix_add,Pi.add_apply,Pi.add_apply,smul_smul,← two_smul ℝ,smul_smul]
    norm_num
  · rw [polarTest,trace_smul,permutedTrace,polarBlock,sumTrace,trace_one,Fintype.card_fin,
      Complex.real_smul]
    simp
    ring

end
end TrimmedKeyl487
