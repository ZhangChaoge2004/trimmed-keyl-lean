import Papers.TrimmedKeyl487.LocalSample
import Papers.TrimmedKeyl487.BellPOVM
import QIT.States.Geometry.PureTargetFidelity

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal
namespace TrimmedKeyl487
noncomputable section
variable {n N M : ℕ} {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]

theorem bellMean (ρ : State (BellIndex n)) (u : Fin n → Bool) :
    (∫ z, bellValue u z ∂localLaw (bellPauli n) ρ) =
      ρ.squaredFidelity (bellFamily u).state := by
  rw [localMean,bellPOVMRead,ρ.squaredFidelity_pure_right_eq_trace]

end
end TrimmedKeyl487
