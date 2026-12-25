import Papers.TrimmedKeyl487.PlaneDensityPos

open MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem flagContinuity (n : ℕ) (hs : 0 < s) (hp : isPlane s P) :
    planeFlagLaw n s P ≪ planeFlagLaw n s (1-P) :=
  (flagToHaar n s P).trans (haarToFlag n hs (balancedComplement hp rfl))

theorem flagDerivative (n : ℕ) (hs : 0 < s) (hp : isPlane s P) :
    (fun U => ((planeFlagLaw n s P).rnDeriv (planeFlagLaw n s (1-P)) U).toReal)
      =ᵐ[rotations (2*s)] fun U => planeDensity n s P U / planeDensity n s (1-P) U :=
  densityDerivative (planeDensityMeas n s P) (planeDensityMeas n s (1-P))
    ((planeDensityPos n hs hp).mono fun _ hx => hx.le)
    (planeDensityPos n hs (balancedComplement hp rfl))

end
end TrimmedKeyl487
