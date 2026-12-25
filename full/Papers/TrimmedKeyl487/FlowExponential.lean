import Papers.TrimmedKeyl487.ReadCross

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

def flowWeight (A : CMatrix (Fin d)) (t : ℝ) (U : FlagUnitary d) :=
  Real.exp (t * TKBounds.sectorRead h A U)

theorem flowWeightContinuous (A : CMatrix (Fin d)) (t : ℝ) :
    Continuous (flowWeight h A t) :=
  Real.continuous_exp.comp (continuous_const.mul (TKBounds.sectorReadContinuous h A))

theorem flowWeightRegular (A : CMatrix (Fin d)) (t : ℝ) :
    flagRegular (fun U => (flowWeight h A t U : ℂ)) :=
  restrictRegular (TKBounds.keylWeightRegular h A t).1

theorem flowWeightStable {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    stableOnRows h (fun U => (flowWeight h A t U : ℂ)) :=
  fun U W => stabilizerWeight h W.property ha t U

theorem flowWeightDirection (A : CMatrix (Fin d)) {B : CMatrix (Fin d)}
    (hb : B.IsHermitian) (t : ℝ) (U : FlagUnitary d) :
    flagCurveDerivative hb (fun V => (flowWeight h A t V : ℂ)) U =
      ((t * TKBounds.sectorDirectional h A B U : ℝ) : ℂ) * (flowWeight h A t U : ℂ) := by
  rw [← extensionFree hb (fun V => (flowWeight h A t V : ℂ)) (TKBounds.keylWeightRegular h A t).1 (fun _ => rfl)]
  exact TKBounds.keylWeightDerivative h A B hb.eq t U

end
end TrimmedKeyl487
