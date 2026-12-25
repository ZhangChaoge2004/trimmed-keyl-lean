import Papers.TrimmedKeyl487.BinaryProtocol
import Papers.TrimmedKeyl487.PaddedList

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d m n a r : ℕ} {F ε δ : ℝ} {Y : Type} [MeasurableSpace Y]

theorem testSign (M : GeneralPOVM Y (Word m n)) (hr : 1 ≤ r) (i : Fin a)
    (ψ φ : PureVector (Fin m)) {A : Fin a → CMatrix (Fin m)}
    {D : Kernel Y (Fin a → ℝ)} [IsMarkovKernel D]
    (ha : listAccuracy M r ε δ A D)
    (hp : ε < (ψ.state.matrix * A i).trace.re)
    (hq : (φ.state.matrix * A i).trace.re < -ε) :
    (1-Real.sqrt (1-ψ.overlapSq φ ^ n))/2 ≤ δ := by
  let S := {z : Fin a → ℝ | 0 < z i}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (measurable_pi_apply i)
  have hacc (v : PureVector (Fin m)) := ha _ v.state.pos v.state.trace_eq_one
    (v.state_matrix_rank_le_one.trans hr)
  have hprob (v : PureVector (Fin m)) := stateBornProb M v.state.pos v.state.trace_eq_one
  apply binaryProtocol M D ψ φ hs
  · let := hprob ψ
    refine (hacc ψ).trans (measureReal_mono fun z hz => ?_)
    change 0 < z i
    linarith only [hp,(abs_le.mp (hz i)).1]
  · let := hprob φ
    have hc : 1-δ ≤ (D ∘ₘ stateBorn M φ.state.pos).real Sᶜ := by
      refine (hacc φ).trans (measureReal_mono fun z hz => ?_)
      change ¬ 0 < z i
      linarith only [hq,(abs_le.mp (hz i)).2]
    rw [probReal_compl_eq_one_sub hs] at hc
    linarith

theorem repeatedTest [NeZero m] (M : GeneralPOVM Y (Word d n)) (h : m ≤ d)
    (hr : 1 ≤ r) (ha : 1 ≤ a) (hm : fixedSuccess M r a F ε δ)
    (ψ φ : PureVector (Fin m)) (A : CMatrix (Fin m)) (hA : A.IsHermitian)
    (hb : ‖A‖ ≤ 1) (ht : A.trace = 0) (hf : (A*A).trace.re ≤ F)
    (hp : ε < (ψ.state.matrix * A).trace.re)
    (hq : (φ.state.matrix * A).trace.re < -ε) :
    (1-Real.sqrt (1-ψ.overlapSq φ ^ n))/2 ≤ δ := by
  obtain ⟨D,hD,hh⟩ := paddedSuccess M h hm (A := fun _ => A)
    (fun _ => hA) (fun _ => hb) (fun _ => ht) (fun _ => hf)
  exact testSign _ hr ⟨0,ha⟩ ψ φ hh hp hq

end
end TrimmedKeyl487
