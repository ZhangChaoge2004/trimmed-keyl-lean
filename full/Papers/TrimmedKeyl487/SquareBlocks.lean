import Papers.TrimmedKeyl487.WordPair
import Papers.TrimmedKeyl487.SubResolution

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped Kronecker ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {d n : ℕ} (a : Diagram d n)

abbrev SquareCopies := SubCopies (squareSpace a)

def squareBlock (s : SquareCopies a) : Matrix (SquareIndex a) (RepIndex s.1) ℂ :=
  (squareEmbedding a)ᴴ * subEmbedding (squareSpace a) s.1 s.2

theorem squareRestores (s : SquareCopies a) :
    squareEmbedding a * squareBlock a s = subEmbedding (squareSpace a) s.1 s.2 := by
  rw [squareBlock,← Matrix.mul_assoc]
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec]
  have hx := subRange _ (squareInvariant a) s.1 s.2
    (show subEmbedding (squareSpace a) s.1 s.2 *ᵥ Pi.single j 1 ∈
      LinearMap.range (subEmbedding (squareSpace a) s.1 s.2).mulVecLin from ⟨_,rfl⟩)
  obtain ⟨v,hv⟩ := hx
  rw [mulVecLin_apply] at hv
  rw [← hv,mulVec_mulVec,Matrix.mul_assoc,squareIso,Matrix.mul_one]

theorem squareBlockIso (s : SquareCopies a) :
    (squareBlock a s)ᴴ * squareBlock a s = 1 := by
  calc
    _ = (squareEmbedding a * squareBlock a s)ᴴ * (squareEmbedding a * squareBlock a s) := by
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (squareEmbedding a)ᴴ,
        squareIso,Matrix.one_mul]
    _ = _ := by rw [squareRestores,subIso]

theorem squareBlockOrthogonal {s t : SquareCopies a} (hne : s ≠ t) :
    (squareBlock a s)ᴴ * squareBlock a t = 0 := by
  calc
    _ = (squareEmbedding a * squareBlock a s)ᴴ * (squareEmbedding a * squareBlock a t) := by
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (squareEmbedding a)ᴴ,
        squareIso,Matrix.one_mul]
    _ = _ := by rw [squareRestores,squareRestores,subOrthogonal _ hne]

theorem squareExhausts :
    subResolution (squareSpace a) * squareEmbedding a = squareEmbedding a := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec]
  exact subResolutionComplete _ (squareInvariant a) ⟨_,rfl⟩

theorem squareComplete :
    ∑ s : SquareCopies a, squareBlock a s * (squareBlock a s)ᴴ = 1 := by
  calc
    _ = (squareEmbedding a)ᴴ * subResolution (squareSpace a) * squareEmbedding a := by
      rw [subResolution,Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [squareBlock,conjTranspose_mul,conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc,squareExhausts,squareIso]

theorem squareIntertwine (X : CMatrix (Fin d)) (s : SquareCopies a) :
    squareAction a X * squareBlock a s = squareBlock a s * repAction s.1 X := by
  have he := congrArg (fun B => (squareEmbedding a)ᴴ * B)
    (subAction (squareSpace a) s.1 s.2 X)
  rw [← squareRestores a s,← Matrix.mul_assoc (tensorPowMatrix X (n+n)),
    squareActionOnImage,Matrix.mul_assoc (squareEmbedding a),← Matrix.mul_assoc,
    squareIso,Matrix.one_mul,Matrix.mul_assoc (squareEmbedding a),← Matrix.mul_assoc,
    squareIso,Matrix.one_mul] at he
  exact he

theorem squareDecomposition (X : CMatrix (Fin d)) :
    squareAction a X = ∑ s : SquareCopies a,
      squareBlock a s * repAction s.1 X * (squareBlock a s)ᴴ := by
  simp_rw [← squareIntertwine,Matrix.mul_assoc (squareAction a X)]
  rw [← Matrix.mul_sum,squareComplete,Matrix.mul_one]

theorem squareBlockAverage [NeZero d] {b : ℕ} (h : b ≤ d) (s : SquareCopies a) :
    (∫ U, (squareBlock a s)ᴴ * squareAction a (randomProjector h U) * squareBlock a s ∂rotations d)
      = ((sectorDim s.1 b : ℂ) / sectorDim s.1 d) • (1 : CMatrix (RepIndex s.1)) := by
  simp_rw [Matrix.mul_assoc,squareIntertwine,← Matrix.mul_assoc (squareBlock a s)ᴴ,
    squareBlockIso,Matrix.one_mul]
  exact outerPlane s.1 h

end
end TrimmedKeyl487
