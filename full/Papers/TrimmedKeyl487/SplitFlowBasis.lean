import Papers.TrimmedKeyl487.SplitExponentAction

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem rectangularQuadratic {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℂ)
    (X : CMatrix ι) (x : κ → ℂ) :
    TKBounds.sectorQuadratic x (Bᴴ * X * B) = TKBounds.sectorQuadratic (B *ᵥ x) X := by
  rw [TKBounds.sectorQuadraticDot,TKBounds.sectorQuadraticDot,← mulVec_mulVec,
    ← mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.star_mulVec]

variable [NeZero d] (h : Fin k → Fin (d+1)) (K : ℕ)

theorem flowBasisExp {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    (modelBasis h)ᴴ * exp (TKBounds.cartanExponent h A t (TKBounds.sectorEta t)) *
      modelBasis h = exp (flowExponent h A t) := by
  apply expCompression _ _ (modelBasis h) (basisIso _)
  have hb : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  simp only [TKBounds.cartanExponent,flowExponent,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,genOnBasis h ha,genOnBasis h hb]

theorem splitFlowLeft {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    (splitBasis h K)ᴴ *
      (exp (TKBounds.cartanExponent (shortCols h K) A t (TKBounds.sectorEta t)) ⊗ₖ
        (1 : CMatrix (FlagIndices (longCols h K)))) * splitBasis h K =
      exp (flowExponent (shortCols h K) A t) ⊗ₖ (1 : CMatrix (ModelIndex (longCols h K))) := by
  rw [splitBasis,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.mul_one,flowBasisExp _ ha t,
    show (modelBasis (longCols h K))ᴴ * modelBasis (longCols h K) = 1 from basisIso _]

theorem splitFlowBasis {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    (splitBasis h K)ᴴ * exp (splitSum
      (TKBounds.cartanExponent (shortCols h K) A t (TKBounds.sectorEta t))
      (TKBounds.cartanExponent (longCols h K) A t (TKBounds.sectorEta t))) * splitBasis h K =
      exp (splitSum (flowExponent (shortCols h K) A t) (flowExponent (longCols h K) A t)) := by
  apply expCompression _ _ _ (splitIso h K)
  have hb : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  simp only [TKBounds.cartanExponent,flowExponent,splitSumLinear,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,splitGeneratorAction h K ha,
    splitGeneratorAction h K hb]

end
end TrimmedKeyl487
