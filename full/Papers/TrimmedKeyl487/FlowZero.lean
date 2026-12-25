import Papers.TrimmedKeyl487.FlowDescent

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

theorem flowLZero (A : CMatrix (Fin d)) : flowL h A 0 = 1 := by
  have he : flowWeight h A 0 = fun _ => 1 := by funext U; simp [flowWeight]
  rw [flowL,he,keylNormalized]

theorem flowIntegratedZero (A : CMatrix (Fin d)) : flowIntegrated h A 0 = 1 := by
  simp [flowIntegrated,flowScale,flowFactor,flowExponent,TKBounds.sectorEta,flowLZero]

theorem flowIntegratedStar {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    (flowIntegrated h A t).IsHermitian := by
  have hl : (flowL h A t).IsHermitian := by
    rw [flowLCompression]
    have hm : (TKBounds.sectorMGF h A t).IsHermitian := TKBounds.sectorMomentSelfAdjoint h _
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hm.eq,
      Matrix.mul_assoc]
  rw [IsHermitian,flowIntegrated,conjTranspose_smul,star_trivial,conjTranspose_mul,
    conjTranspose_mul,(flowFactorStar h ha t).eq,hl.eq,Matrix.mul_assoc]

end
end TrimmedKeyl487
