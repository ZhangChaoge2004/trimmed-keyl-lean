import Papers.TrimmedKeyl487.ShapeIntegralBound

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

def goodShapes (d n : ℕ) (x : ℝ) : Finset (Diagram d n) :=
  Finset.univ.filter (fun a => (discarded (heights a) (cutoff d n) : ℝ) ≤ n*x/4)

def goodFactor (d n r : ℕ) (A : CMatrix (Fin d)) (t x : ℝ) : ℝ :=
  Real.exp (t*n*x/4 + (n + (min (cutoff d n) r : ℕ) * (A*A).trace.re) * t^2)

theorem goodShapeFactor {x t : ℝ} (ht : 0 ≤ t) {a : Diagram d n} (hg : a ∈ goodShapes d n x)
    (r : ℕ) (A : CMatrix (Fin d)) :
    Real.exp (t * discarded (heights a) (cutoff d n) +
      (n + (min (cutoff d n) r : ℕ) * (A*A).trace.re) * t^2) ≤ goodFactor d n r A t x := by
  apply Real.exp_le_exp.mpr
  apply add_le_add_left
  have he := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hg).2 ht
  rwa [← mul_div_assoc,← mul_assoc t] at he

theorem goodTraceNonneg {ρ A : CMatrix (Fin d)} (hp : ρ.PosSemidef) (a : Diagram d n)
    (ha : A.IsHermitian) (t : ℝ) :
    0 ≤ (exp (t • repGenerator a A) * blockState (jointBlocks d n) a ρ).trace.re := by
  rw [jointState,Matrix.mul_smul,trace_smul,nsmul_eq_mul,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (Complex.nonneg_iff.mp (repTraceNonnegative a hp ha t)).1

end
end TrimmedKeyl487
