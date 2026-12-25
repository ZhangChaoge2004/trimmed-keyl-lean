import Papers.TrimmedKeyl487.GUEExchange
import Papers.TrimmedKeyl487.OUVelocity

open MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {t : ℝ}

def ouReflection (t : ℝ) (p : E × E) :=
  (ouPoint t p.1 p.2,ouCross t p.1 p.2)

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem ouReflectionContinuous (t : ℝ) : Continuous (ouReflection (E:=E) t) := by
  unfold ouReflection ouPoint ouCross
  fun_prop

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem ouReflectedFirst (ht : 0 ≤ t) (x z : E) :
    ouPoint t (ouPoint t x z) (ouCross t x z) = x := by
  have hu : Real.exp (-2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he : Real.exp (-t)^2 + Real.sqrt (1-Real.exp (-2*t))^2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hu),sq,← Real.exp_add,show -t + -t = -2*t by ring]
    ring
  exact congrArg Prod.snd (reflectedSwap he (x,z))

theorem ouReflectionLaw (ht : 0 ≤ t) :
    ((stdGaussian E).prod (stdGaussian E)).map (ouReflection t) =
      (stdGaussian E).prod (stdGaussian E) := by
  have hs : Real.exp (-2*t) = Real.exp (-t)^2 := by
    rw [show -2*t = -t + -t by ring,Real.exp_add,sq]
  have he : ouReflection (E:=E) t =
      reflectedPair (Real.exp (-t)) (Real.sqrt (1-Real.exp (-t)^2)) := by
    funext p
    simp only [ouReflection,ouPoint,ouCross,hs,reflectedPair,mixInput]
  rw [he,standardReflection _ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))]

theorem ouReflectionIntegral (ht : 0 ≤ t) {f : E × E → ℝ}
    (hi : Integrable f ((stdGaussian E).prod (stdGaussian E))) :
    (∫ x, ∫ z, f (ouPoint t x z,ouCross t x z) ∂stdGaussian E ∂stdGaussian E) =
    ∫ x, ∫ z, f (x,z) ∂stdGaussian E ∂stdGaussian E := by
  let μ := stdGaussian E
  have hm := (ouReflectionContinuous (E:=E) t).measurable
  have hp : Integrable f ((μ.prod μ).map (ouReflection t)) := by
    rw [ouReflectionLaw ht]
    exact hi
  have hj := (integrable_map_measure hp.aestronglyMeasurable hm.aemeasurable).mp hp
  have he := integral_map hm.aemeasurable hp.aestronglyMeasurable
  erw [ouReflectionLaw ht,integral_prod _ hi,integral_prod _ hj] at he
  exact he.symm

end
end TrimmedKeyl487
