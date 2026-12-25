import Papers.TrimmedKeyl487.CartanByDifferentiation
import Papers.TrimmedKeyl487.ModelSpectrum
import Papers.TrimmedKeyl487.FlowTesting

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d]

theorem modelGeneratorOrder (h : Fin k → Fin (d+1)) {A : CMatrix (Fin d)}
    (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    let J : ℝ := (∑ i, (h i).val : ℕ)
    (-J) • (1 : CMatrix (ModelIndex h)) ≤ modelGen h A ∧
    modelGen h A ≤ J • (1 : CMatrix (ModelIndex h)) ∧
    0 ≤ modelGen h (A*A) ∧ modelGen h (A*A) ≤ J • (1 : CMatrix (ModelIndex h)) := by
  let J : ℝ := (∑ i, (h i).val : ℕ)
  have hh (r : ℝ) : (r • (1 : CMatrix (ModelIndex h))).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_one]
  have hb : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  refine ⟨quadraticDeterminesOrder (hh (-J)) (modelGenStar h ha) ?_,
    quadraticDeterminesOrder (modelGenStar h ha) (hh J) ?_,
    quadraticDeterminesOrder Matrix.isHermitian_zero (modelGenStar h hb) ?_,
    quadraticDeterminesOrder (modelGenStar h hb) (hh J) ?_⟩
  · intro x
    change TKBounds.sectorQuadratic x _ ≤ TKBounds.sectorQuadratic x _
    rw [TKBounds.sectorQuadraticScale,neg_mul]
    exact (abs_le.mp (modelSpectrum h ha hn x).1).1
  · intro x
    change TKBounds.sectorQuadratic x _ ≤ TKBounds.sectorQuadratic x _
    rw [TKBounds.sectorQuadraticScale]
    exact (abs_le.mp (modelSpectrum h ha hn x).1).2
  · intro x
    rw [map_zero]
    exact (modelSpectrum h ha hn x).2.1
  · intro x
    change TKBounds.sectorQuadratic x _ ≤ TKBounds.sectorQuadratic x _
    rw [TKBounds.sectorQuadraticScale]
    exact (modelSpectrum h ha hn x).2.2

end
end TrimmedKeyl487
