import Papers.TrimmedKeyl487.GoodCenteredWeight

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d]

theorem goodCenteredMoment {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (hρ : ρ.trace = 1)
    (hn : 0 < n) {r : ℕ} (hr : ρ.rank ≤ r) {A : CMatrix (Fin d)}
    (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (hz : A.trace = 0) (x : ℝ) :
    TKBounds.TruncMoment (recordLaw hp n) {z | (jCount z : ℝ) ≤ n*x/4}
      (TKBounds.queryError decoder ρ A) n x ((min (cutoff d n) r : ℕ) * (A*A).trace.re) := by
  intro t ht hh
  dsimp only
  rw [goodCenteredWeight]
  refine ⟨(goodRecordIntegral hp hn ha hz t x).1.const_mul _,?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (goodRecordBound hp hn hr ha hb hz ht hh x)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (centeredPowerBound hp hρ ha hb t n)
    (show 0 ≤ goodFactor d n r A t x from (Real.exp_pos _).le)).trans_eq ?_
  rw [goodFactor,← Real.exp_add]
  congr 1
  ring

end
end TrimmedKeyl487
