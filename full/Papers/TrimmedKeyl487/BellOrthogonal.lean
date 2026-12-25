import Papers.TrimmedKeyl487.BellPOVM
import Papers.TrimmedKeyl487.FidelityGap

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {v w : PureVector I} {ε : ℝ}

theorem bellFlipNe (b : Bool) (x : Fin 2) : bellFlip b x ≠ bellFlip (!b) x := by
  cases b <;> fin_cases x <;> decide

theorem bellOrthogonal {n : ℕ} (hn : 0 < n) (u : Fin n → Bool) :
    (bellFamily u).overlap (bellFamily (fun i => !(u i))) = 0 := by
  unfold PureVector.overlap
  apply Finset.sum_eq_zero
  intro x _
  have h : bellMatching u x.1 ≠ bellMatching (fun i => !(u i)) x.1 := by
    intro he
    exact bellFlipNe (u ⟨0,hn⟩) (x.1 ⟨0,hn⟩) (congrFun he ⟨0,hn⟩)
  simp only [bellFamily,PureVector.maximallyEntangled_amp]
  split_ifs with h1 h2
  · exact (h (h1.trans h2.symm)).elim
  all_goals simp

end
end TrimmedKeyl487
