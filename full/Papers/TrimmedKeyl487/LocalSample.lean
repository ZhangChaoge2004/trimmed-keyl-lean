import Papers.TrimmedKeyl487.FiniteCopies
import Papers.TrimmedKeyl487.RepeatedPOVM

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal
namespace TrimmedKeyl487
noncomputable section
variable {n N M : ℕ} {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

theorem localSample (E : POVM Y I) (ρ : State I) (N : ℕ) :
    localLaw (finiteCopies E N) (ρ.tensorPower N) =
      Measure.pi (fun _ : Fin N => localLaw E ρ) := by
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.pi_singleton,localAtom,finiteCopiesPair,positiveProduct (fun i =>
    positivePair ρ.pos (E.pos (z i)))]
  exact Finset.prod_congr rfl fun i _ => (localAtom E ρ (z i)).symm

end
end TrimmedKeyl487
