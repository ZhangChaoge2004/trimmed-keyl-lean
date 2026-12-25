import Papers.TrimmedKeyl487.LowDimension
import QIT.Symmetry.DeFinetti.RennerProjectors

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n h : ℕ}

theorem lowAction (v : PureVector (Option α)) (w : TensorPower (Option α) n) :
    (lowProjector α n h *ᵥ (v.tensorPower n).amp) w =
      if excitationCount (α := α) n w ≤ h then (v.tensorPower n).amp w else 0 := by
  rw [lowProjector,← mulVec_mulVec,
    (mem_symmetric_iff_symmetricProjectionMatrix_mulVec_eq_self (a := Option α) n _).mp
      (v.tensorPower_amp_mem_symmetricSubspace n),excitationCutAction]

theorem highAction (v : PureVector (Option α)) (w : TensorPower (Option α) n) :
    ((1 - lowProjector α n h) *ᵥ (v.tensorPower n).amp) w =
      if h < excitationCount (α := α) n w then (v.tensorPower n).amp w else 0 := by
  rw [sub_mulVec,one_mulVec,Pi.sub_apply,lowAction]
  split <;> split <;> first | omega | simp

end
end TrimmedKeyl487
