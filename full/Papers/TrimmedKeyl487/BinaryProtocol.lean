import Papers.TrimmedKeyl487.OutputBorn
import Papers.TrimmedKeyl487.PureCopies
import Papers.TrimmedKeyl487.PlantedRecords

open QIT QIT.TensorPower Matrix MeasureTheory Set ProbabilityTheory
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X] {d n : ℕ} {δ : ℝ}
    (M : GeneralPOVM Y (Word d n)) (D : Kernel Y X) [IsMarkovKernel D]

theorem outputTest {S : Set X} (hs : MeasurableSet S) :
    ∃ T : BinaryHypothesisTest (Word d n), ∀ (ρ : CMatrix (Fin d)) (hp : ρ.PosSemidef),
      ρ.trace = 1 → (D ∘ₘ stateBorn M hp).real S =
        (tensorPowMatrix ρ n * T.acceptRhoEffect).trace.re := by
  classical
  let f : X → Bool := S.piecewise (fun _ => true) (fun _ => false)
  have hf : Measurable f := Measurable.piecewise hs measurable_const measurable_const
  have hc : f ⁻¹' {true} = S := by
    ext x
    by_cases hx : x ∈ S <;> simp [f,Set.piecewise,hx]
  let K := Kernel.deterministic f hf ∘ₖ D
  refine ⟨finiteOutput M K,fun ρ hp ht => ?_⟩
  have hh := outputBorn M K (tensorPowMatrix_posSemidef hp n) (densityCopies hp ht n).2
    (measurableSet_singleton true)
  unfold K at hh
  rw [← Measure.comp_assoc,Measure.deterministic_comp_eq_map hf,
    map_measureReal_apply hf (measurableSet_singleton _),hc] at hh
  exact hh

theorem binaryProtocol (ψ φ : PureVector (Fin d)) {S : Set X} (hs : MeasurableSet S)
    (hp : 1-δ ≤ (D ∘ₘ stateBorn M ψ.state.pos).real S)
    (hq : (D ∘ₘ stateBorn M φ.state.pos).real S ≤ δ) :
    (1-Real.sqrt (1-ψ.overlapSq φ ^ n))/2 ≤ δ := by
  obtain ⟨T,hT⟩ := outputTest M D hs
  rw [hT _ ψ.state.pos ψ.state.trace_eq_one] at hp
  rw [hT _ φ.state.pos φ.state.trace_eq_one] at hq
  refine (pureHelstrom ψ φ n T).trans ?_
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re]
  linarith only [hp,hq]

end
end TrimmedKeyl487
