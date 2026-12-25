import Papers.TrimmedKeyl487.FlowExponential

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

variable [NeZero d]

def flowL (A : CMatrix (Fin d)) (t : ℝ) := keylMoment h (flowWeight h A t)

def flowSlope (A : CMatrix (Fin d)) (t : ℝ) :=
  keylMoment h (fun U => TKBounds.sectorRead h A U * flowWeight h A t U)

def flowH (A : CMatrix (Fin d)) (t : ℝ) :=
  keylMoment h (fun U => gradientEnvelope h A U * flowWeight h A t U)

theorem flowLCompression (A : CMatrix (Fin d)) (t : ℝ) :
    flowL h A t = (modelBasis h)ᴴ * TKBounds.sectorMGF h A t * modelBasis h :=
  keylIntegral h _ (flowWeightContinuous h A t)

theorem flowSlopeCompression (A : CMatrix (Fin d)) (t : ℝ) :
    flowSlope h A t = (modelBasis h)ᴴ * TKBounds.sectorMGFDerivative h A t * modelBasis h :=
  keylIntegral h _ ((TKBounds.sectorReadContinuous h A).mul (flowWeightContinuous h A t))

theorem flowHCompression (A : CMatrix (Fin d)) (t : ℝ) :
    flowH h A t = (modelBasis h)ᴴ * TKBounds.sectorAuxMoment h A t * modelBasis h :=
  keylIntegral h _ (((TKBounds.sectorReadContinuous h (A*A)).add continuous_const).mul
    (flowWeightContinuous h A t))

end
end TrimmedKeyl487
