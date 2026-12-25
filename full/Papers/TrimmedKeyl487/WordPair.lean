import Papers.TrimmedKeyl487.PosteriorLaw
import Papers.TrimmedKeyl487.Cut

open QIT QIT.TensorPower Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section

variable {d n m : ℕ}

def wordPair (d m : ℕ) : (n : ℕ) → Word d (m+n) ≃ Word d n × Word d m
  | 0 => ⟨fun w => (⟨⟩,w),fun p => p.2,fun _ => rfl,fun _ => rfl⟩
  | n+1 => (Equiv.prodCongr (Equiv.refl (Fin d)) (wordPair d m n)).trans
      (Equiv.prodAssoc (Fin d) (Word d n) (Word d m)).symm

theorem wordPairWeight (m : ℕ) : ∀ n (w : Word d (m+n)) (i : Fin d),
    weight (m+n) w i =
      weight n (wordPair d m n w).1 i + weight m (wordPair d m n w).2 i
  | 0, w, i => by exact (zero_add (weight m w i)).symm
  | n+1, w, i => by
    change (if i = w.1 then 1 else 0) + weight (m+n) w.2 i =
      ((if i = w.1 then 1 else 0) + weight n (wordPair d m n w.2).1 i) +
        weight m (wordPair d m n w.2).2 i
    rw [wordPairWeight m n,add_assoc]

theorem wordPairCopies (X : CMatrix (Fin d)) (m : ℕ) : ∀ n,
    tensorPowMatrix X (m+n) = (tensorPowMatrix X n ⊗ₖ tensorPowMatrix X m).submatrix
      (wordPair d m n) (wordPair d m n)
  | 0 => by
    ext i j
    have he : (1 : CMatrix (Word d 0)) PUnit.unit PUnit.unit = (1 : ℂ) :=
      Matrix.one_apply_eq (n := Word d 0) (α := ℂ) PUnit.unit
    exact ((congrArg (fun v : ℂ => v * tensorPowMatrix X m i j) he).trans (one_mul _)).symm
  | n+1 => by
    ext i j
    change X i.1 j.1 * tensorPowMatrix X (m+n) i.2 j.2 =
      X i.1 j.1 * tensorPowMatrix X n (wordPair d m n i.2).1 (wordPair d m n j.2).1 *
        tensorPowMatrix X m (wordPair d m n i.2).2 (wordPair d m n j.2).2
    rw [wordPairCopies X m n,submatrix_apply,kroneckerMap_apply,mul_assoc]

abbrev SquareIndex (a : Diagram d n) := RepIndex a × RepIndex a

def squareAction (a : Diagram d n) (X : CMatrix (Fin d)) : CMatrix (SquareIndex a) :=
  repAction a X ⊗ₖ repAction a X

def squareEmbedding (a : Diagram d n) : Matrix (Word d (n+n)) (SquareIndex a) ℂ :=
  (directEmbedding a ⊗ₖ directEmbedding a).submatrix (wordPair d n n) id

theorem squareIso (a : Diagram d n) : (squareEmbedding a)ᴴ * squareEmbedding a = 1 := by
  rw [squareEmbedding,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  exact pairIso (modelIso _ _) (modelIso _ _)

theorem squareActionOnImage (a : Diagram d n) (X : CMatrix (Fin d)) :
    tensorPowMatrix X (n+n) * squareEmbedding a = squareEmbedding a * squareAction a X := by
  rw [squareEmbedding,wordPairCopies X n n,submatrix_mul_equiv,← mul_kronecker_mul,
    directEmbedding,modelIntertwine, mul_kronecker_mul]
  ext i j
  rfl

def squareSpace (a : Diagram d n) := LinearMap.range (squareEmbedding a).mulVecLin

theorem squareInvariant (a : Diagram d n) : TensorInvariant (squareSpace a) := by
  intro X x hx
  obtain ⟨v,rfl⟩ := hx
  refine ⟨squareAction a X *ᵥ v,?_⟩
  rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,squareActionOnImage]

theorem squareTrace (a : Diagram d n) (E : CMatrix (RepIndex a)) (X : CMatrix (Fin d)) :
    (E * repAction a X).trace ^ 2 = ((E ⊗ₖ E) * squareAction a X).trace := by
  rw [squareAction,← mul_kronecker_mul,trace_kronecker,sq]

end
end TrimmedKeyl487
