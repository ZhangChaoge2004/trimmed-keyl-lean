import Papers.TrimmedKeyl487.GoodQueryTail

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] {ρ A : CMatrix (Fin d)} {r : ℕ} {x ε F : ℝ}

omit [NeZero d] in
theorem queryErrorNeg (z : Outcome d n) (ρ A : CMatrix (Fin d)) :
    TKBounds.queryError decoder ρ (-A) z = -TKBounds.queryError decoder ρ A z := by
  simp [TKBounds.queryError,sub_eq_add_neg,add_comm]

theorem goodTwoTails (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) (hn : 0 < n) (hr : ρ.rank ≤ r)
    (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (hz : A.trace = 0)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    let B := queryTail n x ((min (cutoff d n) r : ℕ) * (A*A).trace.re)
    (recordLaw hp n).real {z | (jCount z : ℝ) ≤ n*x/4 ∧ x < TKBounds.queryError decoder ρ A z} ≤ B ∧
    (recordLaw hp n).real {z | (jCount z : ℝ) ≤ n*x/4 ∧ x < -TKBounds.queryError decoder ρ A z} ≤ B := by
  refine ⟨goodQueryTail hp hρ hn hr ha hb hz hx hx1,?_⟩
  have hl := goodQueryTail hp hρ hn hr ha.neg (by rwa [norm_neg])
    (by rw [trace_neg,hz,neg_zero]) hx hx1
  simpa only [queryErrorNeg,neg_mul_neg] using hl

end
end TrimmedKeyl487
