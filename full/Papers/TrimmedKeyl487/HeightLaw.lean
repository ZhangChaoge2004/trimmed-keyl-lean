import Papers.TrimmedKeyl487.HeightMass
import Papers.TrimmedKeyl487.IdleTrim

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d] {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef)

def heightLaw (n L : ℕ) :=
  TKBounds.cartanJointLaw (fun a : Diagram d n => diagramBlock hp a) L

theorem heightLawProbability (ht : ρ.trace = 1) (n L : ℕ) :
    IsProbabilityMeasure (heightLaw hp n L) := by
  apply TKBounds.cartanJointProbability _ _ (diagramSupport hp)
  simp_rw [diagramMass hp]
  rw [← Complex.re_sum,physicalNormalization n ht,Complex.one_re]

omit [NeZero d] in
theorem heightLawUntrimmed (a : Diagram d n) (U : FlagUnitary d) :
    (diagramBlock hp a).weight d U =
      (blockState (jointBlocks d n) a ρ * keylDensity (heights a) U).trace.re := by
  have hh : rowAt (heights a) d = 0 := rowAtPadding _ _ le_rfl
  rw [← idleTrim hh U]
  exact (trimDensityFlag _ _ _ _).symm

end
end TrimmedKeyl487
