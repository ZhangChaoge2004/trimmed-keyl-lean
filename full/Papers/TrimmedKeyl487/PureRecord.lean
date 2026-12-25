import Papers.TrimmedKeyl487.RowRecordLaw

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d] {ρ : CMatrix (Fin d)}

theorem pureRecordEvent (hn : 0 < n) (ψ : PureVector (Fin d)) {S : Set (Outcome d n)}
    (hs : MeasurableSet S) :
    ENNReal.ofReal (((trimmedPOVM d n).effect S * (ψ.tensorPower n).state.matrix).trace.re) =
      ∫⁻ U in Prod.mk (rowLabel d n) ⁻¹' S,
        ENNReal.ofReal ((sectorDim (rowLabel d n) d : ℝ) * ‖(firstPure U).overlap ψ‖^(2*n))
          ∂rotations d := by
  rw [pureCopies,rowRecordEvent hn ψ.state.pos ψ.state_matrix_rank_le_one hs]
  simp_rw [pureShare,pow_mul]

end
end TrimmedKeyl487
