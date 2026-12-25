import Papers.TrimmedKeyl487.LevelLaw
import Papers.TrimmedKeyl487.LowAction

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def excitationTail (v : PureVector (Option α)) (n h : ℕ) :=
  excitationAvg v n (fun j => if h < j then 1 else 0)

theorem highNorm (v : PureVector (Option α)) (n h : ℕ) :
    ‖WithLp.toLp 2 ((1 - lowProjector α n h) *ᵥ (v.tensorPower n).amp)‖^2 =
      excitationTail v n h := by
  rw [EuclideanSpace.norm_sq_eq,excitationTail,excitationAvg]
  refine Finset.sum_congr rfl fun w _ => ?_
  change ‖((1 - lowProjector α n h) *ᵥ (v.tensorPower n).amp) w‖^2 = _
  rw [highAction]
  split <;> simp

theorem tailComplement (v : PureVector (Option α)) (n h : ℕ) :
    excitationTail v n h = 1 - ∑ j ∈ Finset.range (h+1), excitationProb v n j := by
  rw [eq_sub_iff_add_eq,← avgConst v n]
  unfold excitationTail excitationProb excitationAvg
  rw [Finset.sum_comm (s := Finset.range (h+1)),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.mul_sum,← mul_add]
  congr 1
  simp only [Finset.sum_ite_eq,Finset.mem_range]
  split <;> split <;> first | omega | simp

end
end TrimmedKeyl487
