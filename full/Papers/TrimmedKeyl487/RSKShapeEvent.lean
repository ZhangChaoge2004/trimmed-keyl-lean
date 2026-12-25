import Papers.TrimmedKeyl487.RSKSchurTrace

open QIT QIT.TensorPower Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskShapeEvent {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (s : Finset (Diagram d n)) :
    (∑ a ∈ s, (physicalWeight a ρ).re) =
      rskProb hp.isHermitian.eigenvalues (fun w => rskDiagram w ∈ s) := by
  simp_rw [rskShapeLaw hp ht]
  unfold rskProb
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : rskDiagram w ∈ s
  · rw [Finset.sum_eq_single_of_mem _ h]
    · simp [h]
    · intro a _ ha
      simp [Ne.symm ha]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun a ha => ite_eq_right
      (show rskDiagram w ≠ a from fun he => h (he.symm ▸ ha))

theorem rskLabelEvent {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (s : Finset (Diagram d n)) :
    ((∑ a ∈ s, labelProjection (physicalBlocks d n) a) * tensorPowMatrix ρ n).trace.re =
      rskProb hp.isHermitian.eigenvalues (fun w => rskDiagram w ∈ s) := by
  rw [Matrix.sum_mul,trace_sum,Complex.re_sum,← rskShapeEvent hp ht]
  simp_rw [physicalLabelMass _ hp.isHermitian]

end TrimmedKeyl487
