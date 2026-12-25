import Papers.TrimmedKeyl487.TruncatedChernoffSharp

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] {ρ A : CMatrix (Fin d)} {r : ℕ} {x ε F : ℝ}

omit [NeZero d] in
theorem querySquareNonneg (ha : A.IsHermitian) : 0 ≤ (A*A).trace.re := by
  have hs := Matrix.posSemidef_conjTranspose_mul_self A
  rw [ha.eq] at hs
  exact (Complex.nonneg_iff.mp hs.trace_nonneg).1

def queryTail (n : ℕ) (x V : ℝ) : ℝ :=
  Real.exp (-(3*(n:ℝ)^2*x^2)/(32*(n+V)))

theorem goodQueryTail (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) (hn : 0 < n) (hr : ρ.rank ≤ r)
    (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (hz : A.trace = 0)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    (recordLaw hp n).real {z | (jCount z : ℝ) ≤ n*x/4 ∧ x < TKBounds.queryError decoder ρ A z} ≤
      queryTail n x ((min (cutoff d n) r : ℕ) * (A*A).trace.re) := by
  let := recordProbability hp n hρ
  exact truncatedChernoffSharp (Nat.cast_pos.mpr hn) hx hx1
    (mul_nonneg (Nat.cast_nonneg _) (querySquareNonneg ha))
    (goodCenteredMoment hp hρ hn hr ha hb hz x)

end
end TrimmedKeyl487
