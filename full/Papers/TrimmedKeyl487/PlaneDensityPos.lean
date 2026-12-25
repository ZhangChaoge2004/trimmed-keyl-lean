import Papers.TrimmedKeyl487.DensityDerivative

open MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem planeDensityMeas (n s : ℕ) {d : ℕ} [NeZero d] (P : CMatrix (Fin d)) :
    Measurable (planeDensity n s P) :=
  measurable_const.mul ((shareContinuous P).measurable.pow_const _)

theorem planeDensityPos (n : ℕ) (hs : 0 < s) (hp : isPlane s P) :
    ∀ᵐ U ∂rotations (2*s), 0 < planeDensity n s P U :=
  (balancedInterior hs hp).mono fun _ hx => mul_pos (balancedScalePos n hs) (pow_pos hx.1 n)

theorem flagToHaar (n : ℕ) (s : ℕ) {d : ℕ} [NeZero d] (P : CMatrix (Fin d)) :
    planeFlagLaw n s P ≪ rotations d := withDensity_absolutelyContinuous _ _

theorem haarToFlag (n : ℕ) (hs : 0 < s) (hp : isPlane s P) :
    rotations (2*s) ≪ planeFlagLaw n s P :=
  withDensity_absolutelyContinuous' (planeDensityMeas n s P).ennreal_ofReal.aemeasurable
    ((planeDensityPos n hs hp).mono fun _ hx => (ENNReal.ofReal_pos.mpr hx).ne')

end
end TrimmedKeyl487
