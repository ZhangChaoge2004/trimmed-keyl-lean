import Papers.TrimmedKeyl487.ClipQuery
import Papers.TrimmedKeyl487.DensityLaw
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {d m a : ℕ} {ρ B : CMatrix (Fin d)}

theorem stateReadBound [NeZero d] (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hb : B.IsHermitian) : |(ρ * B).trace.re| ≤ ‖B‖ := by
  have hi := IsSelfAdjoint.le_algebraMap_norm_self B hb
  have lo := IsSelfAdjoint.neg_algebraMap_norm_le_self B hb
  rw [Algebra.algebraMap_eq_smul_one] at hi lo
  have hu := (Complex.nonneg_iff.mp (positivePair hp
    (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hi)))).1
  have hl := (Complex.nonneg_iff.mp (positivePair hp
    (nonneg_iff_posSemidef.mp (sub_nonneg.mpr lo)))).1
  simp only [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, trace_sub,
    trace_neg, trace_smul, ht, Complex.real_smul, mul_one, Complex.sub_re, Complex.neg_re,
    Complex.ofReal_re] at hu hl
  exact abs_le.mpr ⟨sub_nonneg.mp hl,sub_nonneg.mp hu⟩

theorem stateReadNear [NeZero d] (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hb : B.IsHermitian) {η : ℝ}
    (hn : ‖A - (7/8:ℝ) • B‖ ≤ η) :
    |(ρ*A).trace.re - (7/8:ℝ) * (ρ*B).trace.re| ≤ η := by
  have hh := (stateReadBound hp ht (ha.sub (hb.smul (show IsSelfAdjoint (7/8:ℝ) from
    star_trivial _)))).trans hn
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,Complex.sub_re,Complex.real_smul,
    Complex.re_ofReal_mul] at hh
  exact hh

end
end TrimmedKeyl487
