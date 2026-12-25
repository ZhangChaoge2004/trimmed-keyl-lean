import Papers.TrimmedKeyl487.ProjectionPair
import Papers.TrimmedKeyl487.FixedList

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k M N r : ℕ} {P : CMatrix (Fin d)}
variable {Y : Type} [MeasurableSpace Y] {ε δ : ℝ}

def flipRead (v : Fin M → ℝ) := fun i => 1-v i

theorem flipReadMeas : Measurable (flipRead (M:=M)) := by unfold flipRead; fun_prop

theorem flipClose (ε : ℝ) (v : Fin M → ℝ) :
    flipRead ⁻¹' closeEstimates ε (flipRead v) = closeEstimates ε v := by
  ext z
  change (∀ i, |1-z i-(1-v i)| ≤ ε) ↔ ∀ i, |z i-v i| ≤ ε
  exact forall_congr' fun i => by rw [sub_sub_sub_cancel_left,abs_sub_comm]

theorem flipAccuracy (E : GeneralPOVM Y (Word d N)) (A : Fin M → CMatrix (Fin d))
    (D : Kernel Y (Fin M → ℝ)) (h : listAccuracy E r ε δ A D) :
    listAccuracy E r ε δ (fun i => 1-A i) (D.map flipRead) := by
  intro ρ hp ht hr
  have he : (fun i => (ρ*(1-A i)).trace.re) = flipRead (fun i => (ρ*A i).trace.re) :=
    funext fun i => complementRead (A i) ht
  rw [← Measure.map_comp _ _ flipReadMeas,map_measureReal_apply flipReadMeas (closeEstimatesMeas _ _),
    he,flipClose]
  exact h ρ hp ht hr

theorem complementEquivalent (E : GeneralPOVM Y (Word d N)) (A : Fin M → CMatrix (Fin d)) :
    (∃ D : Kernel Y (Fin M → ℝ), IsMarkovKernel D ∧ listAccuracy E r ε δ A D) ↔
    (∃ D : Kernel Y (Fin M → ℝ), IsMarkovKernel D ∧
      listAccuracy E r ε δ (fun i => 1-A i) D) := by
  constructor
  · rintro ⟨D,hD,h⟩
    exact ⟨D.map flipRead,Kernel.IsMarkovKernel.map D flipReadMeas,flipAccuracy E A D h⟩
  rintro ⟨D,hD,h⟩
  refine ⟨D.map flipRead,Kernel.IsMarkovKernel.map D flipReadMeas,?_⟩
  simpa only [sub_sub_cancel] using flipAccuracy E (fun i => 1-A i) D h

end
end TrimmedKeyl487
