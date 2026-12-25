import Papers.TrimmedKeyl487.ModelGenerator

open QIT Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem modelQuadratic (A : CMatrix (FlagIndices h)) (x : ModelIndex h → ℂ) :
    TKBounds.sectorQuadratic x ((modelBasis h)ᴴ * A * modelBasis h) =
      TKBounds.sectorQuadratic (modelBasis h *ᵥ x) A := by
  rw [TKBounds.sectorQuadraticDot,TKBounds.sectorQuadraticDot,← mulVec_mulVec,
    ← mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.star_mulVec]

theorem modelLength (x : ModelIndex h → ℂ) :
    TKBounds.sectorQuadratic (modelBasis h *ᵥ x) 1 = TKBounds.sectorQuadratic x 1 := by
  rw [← modelQuadratic,Matrix.mul_one,show (modelBasis h)ᴴ * modelBasis h = 1 from basisIso _]

theorem modelSpectrum [NeZero d] {A : CMatrix (Fin d)}
    (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) (x : ModelIndex h → ℂ) :
    let J := ((∑ b, (h b).val : ℕ) : ℝ)
    |TKBounds.sectorQuadratic x (modelGen h A)| ≤ J * TKBounds.sectorQuadratic x 1 ∧
    0 ≤ TKBounds.sectorQuadratic x (modelGen h (A*A)) ∧
    TKBounds.sectorQuadratic x (modelGen h (A*A)) ≤ J * TKBounds.sectorQuadratic x 1 := by
  have hb : ‖A*A‖ ≤ 1 := (norm_mul_le _ _).trans (by simpa using mul_le_mul hn hn (norm_nonneg _) zero_le_one)
  have he := TKBounds.cartanDiscardSpectralBounds h A ha hn (modelBasis h *ᵥ x)
  have hs := TKBounds.cartanDiscardSpectralBounds h (A*A)
    (show (A*A).IsHermitian from by rw [Matrix.IsHermitian,conjTranspose_mul,ha.eq]) hb (modelBasis h *ᵥ x)
  simp only [modelLength] at he hs
  simp only [modelGen,modelQuadratic,Nat.cast_sum]
  exact ⟨he.1,he.2,(le_abs_self _).trans hs.1⟩

end
end TrimmedKeyl487
