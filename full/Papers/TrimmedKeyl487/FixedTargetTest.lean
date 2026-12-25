import Papers.TrimmedKeyl487.BinaryProtocol
import Papers.TrimmedKeyl487.FidelityGap

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I Y : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Y] {N n : ℕ} {ε δ : ℝ}
variable (E : GeneralPOVM Y (TensorPower I N)) (D : Kernel Y ℝ) [IsMarkovKernel D]

def fixedTargetAccuracy (v : PureVector I) (ε δ : ℝ) : Prop :=
  ∀ ρ : State I, 1-δ ≤ (D ∘ₘ bornMeasure E (tensorPowMatrix_posSemidef ρ.pos N)).real
    {a | |a - ρ.squaredFidelity v.state| ≤ ε}

theorem fidelityThresholdTest :
    ∃ T : BinaryHypothesisTest (TensorPower I N), ∀ ρ : State I,
      (D ∘ₘ bornMeasure E (tensorPowMatrix_posSemidef ρ.pos N)).real (Ioi (1/2)) =
        (tensorPowMatrix ρ.matrix N * T.acceptRhoEffect).trace.re := by
  classical
  let f : ℝ → Bool := (Ioi (1/2)).piecewise (fun _ => true) (fun _ => false)
  have hf : Measurable f := Measurable.piecewise measurableSet_Ioi measurable_const measurable_const
  have hc : f ⁻¹' {true} = Ioi (1/2) := by
    ext x
    simp [f,Set.piecewise]
  let K := Kernel.deterministic f hf ∘ₖ D
  refine ⟨finiteOutput E K,fun ρ => ?_⟩
  have hh := outputBorn E K (tensorPowMatrix_posSemidef ρ.pos N)
    (densityCopies ρ.pos ρ.trace_eq_one N).2 (measurableSet_singleton true)
  unfold K at hh
  rw [← Measure.comp_assoc,Measure.deterministic_comp_eq_map hf,
    map_measureReal_apply hf (measurableSet_singleton _),hc] at hh
  exact hh

end
end TrimmedKeyl487
