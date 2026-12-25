import Papers.TrimmedKeyl487.BookList
import Papers.TrimmedKeyl487.OutputBorn

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m a H n : ℕ} {Y : Type} [MeasurableSpace Y]

theorem decodeOutput [NeZero H] (M : GeneralPOVM Y (Word m n))
    (D : Kernel Y (Fin a → ℝ)) [IsMarkovKernel D] (ha : H ≤ a) :
    ∃ E : POVM (Fin H) (Word m n), ∀ (ρ : CMatrix (Fin m)) (hp : ρ.PosSemidef),
      ρ.trace = 1 → ∀ i : Fin H,
        (D ∘ₘ stateBorn M hp).real (bookPick ha ⁻¹' {i}) =
        (tensorPowMatrix ρ n * E.effects i).trace.re := by
  let K := Kernel.deterministic _ (bookPickMeas ha) ∘ₖ D
  refine ⟨finiteOutput M K,fun ρ hp ht i => ?_⟩
  have hh := outputBorn M K (tensorPowMatrix_posSemidef hp n) (densityCopies hp ht n).2
    (measurableSet_singleton i)
  unfold K at hh
  rw [← Measure.comp_assoc,Measure.deterministic_comp_eq_map (bookPickMeas ha),
    map_measureReal_apply (bookPickMeas ha) (measurableSet_singleton _)] at hh
  exact hh

end
end TrimmedKeyl487
