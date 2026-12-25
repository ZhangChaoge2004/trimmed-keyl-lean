import Papers.TrimmedKeyl487.SplitCommutation

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem discardGeneratorFloor [NeZero d] (l : Fin k → Fin (d+1))
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    (-(t * (∑ j, (l j).val : ℕ) : ℝ)) • (1 : CMatrix (ModelIndex l)) ≤ flowExponent l A t := by
  apply quadraticDeterminesOrder _ (flowExponentStar l ha t)
  · intro x
    obtain ⟨habs,hpos,_⟩ := modelSpectrum l ha hn x
    have hx := mul_le_mul_of_nonneg_left (abs_le.mp habs).1 ht
    have hy := mul_nonneg (TKBounds.sectorEtaSmall ht hh).1 hpos
    change TKBounds.sectorQuadratic x _ ≤ TKBounds.sectorQuadratic x _
    rw [flowExponent,TKBounds.sectorQuadraticAdd,TKBounds.sectorQuadraticScale,
      TKBounds.sectorQuadraticScale,TKBounds.sectorQuadraticScale]
    linarith only [hx,hy]
  · rw [IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_one]

end
end TrimmedKeyl487
