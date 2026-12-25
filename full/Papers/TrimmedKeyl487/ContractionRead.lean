import Papers.TrimmedKeyl487.ReadVariance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
variable {d : ℕ}

theorem contractionRead {ρ A : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) : |(ρ*A).trace.re| ≤ 1 := by
  have hq := posSemidef_conjTranspose_mul_self A
  rw [ha.eq] at hq
  have hb : ‖A*A‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by simpa using mul_le_mul hn hn (norm_nonneg _) zero_le_one)
  have hle : A*A ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg (A*A) hq.nonneg).mp hb
  have hu : (1-A*A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have he := (Complex.nonneg_iff.mp (positivePair hp hu)).1
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,ht,Complex.one_re] at he
  rw [abs_le]
  constructor <;> nlinarith [traceVariance hp ht ha]

end TrimmedKeyl487
