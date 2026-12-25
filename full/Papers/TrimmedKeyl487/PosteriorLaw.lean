import Papers.TrimmedKeyl487.ProjectedDensity

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {Y : Type} [MeasurableSpace Y] {d n b r : ℕ} (M : GeneralPOVM Y (Word d n))
  (h : b ≤ d) (k : r ≤ b)

include k in
theorem projectedFormulaAE (hr : 0 < r) :
    ∀ᵐ z ∂recordPrior M r,
      let E := schurDensity M z.1 z.2
      0 < sectorDim z.1 b ∧ 0 < E.trace.re ∧
        ∀ P : CMatrix (Fin d), P.PosSemidef →
        projectedDensity M b r z P = ((sectorDim z.1 d : ℝ) / sectorDim z.1 b) *
          ((E * repAction z.1 P).trace.re / E.trace.re) := by
  filter_upwards [priorSupport M r] with z hz
  have hp := (marginalPositive z.1 (schurDensity M z.1 z.2) hr).mp hz
  refine ⟨supportedOuter z.1 k hp.1,hp.2,?_⟩
  intro P hP
  rw [projectedDensity,planePosterior,ite_eq_left hp]
  exact max_eq_right (mul_nonneg (by positivity)
    (div_nonneg (scoreNonneg _ _ (densityPositive M _ _) hP) hp.2.le))

variable [NeZero d]

theorem projectedIntegrable (r : ℕ) (z : Record d n Y) :
    Integrable (projectedDensity M b r z) (planeHaar h) := by
  rw [planeHaar,integrable_map_measure (projectedContinuous M b r z).aestronglyMeasurable
    (outerContinuous h).aemeasurable]
  exact ((projectedContinuous M b r z).comp (outerContinuous h)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem projectedPowerIntegrable (r m : ℕ) (z : Record d n Y) :
    Integrable (fun P => projectedDensity M b r z P ^ m) (planeHaar h) := by
  have hc : Continuous (fun P => projectedDensity M b r z P ^ m) :=
    (projectedContinuous M b r z).pow m
  rw [planeHaar,integrable_map_measure hc.aestronglyMeasurable (outerContinuous h).aemeasurable]
  exact (hc.comp (outerContinuous h)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include k in
theorem projectedSecondGeOne (z : Record d n Y) :
    1 ≤ ∫ P, (projectedDensity M b r z P)^2 ∂planeHaar h := by
  have he := integral_mono ((projectedIntegrable M h r z).const_mul (2 : ℝ))
    ((projectedPowerIntegrable M h r 2 z).add (integrable_const (1 : ℝ)))
    (show (fun P => 2 * projectedDensity M b r z P) ≤
      (fun P => projectedDensity M b r z P ^ 2) + (fun _ => (1 : ℝ)) from by
      intro P
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (projectedDensity M b r z P - 1)])
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,projectedNormalized M h k,
    integral_add (projectedPowerIntegrable M h r 2 z) (integrable_const (1 : ℝ)),
    integral_const,probReal_univ,one_smul] at he
  linarith

def posteriorLaw (h : b ≤ d) (r : ℕ) (z : Record d n Y) :=
  (planeHaar h).withDensity fun P => ENNReal.ofReal (projectedDensity M b r z P)

theorem posteriorLawEvent (r : ℕ) (z : Record d n Y) {T : Set (CMatrix (Fin d))}
    (ht : MeasurableSet T) :
    posteriorLaw M h r z T =
      ENNReal.ofReal (∫ P in T, projectedDensity M b r z P ∂planeHaar h) := by
  rw [posteriorLaw,withDensity_apply _ ht]
  exact (ofReal_integral_eq_lintegral_ofReal (projectedIntegrable M h r z).integrableOn
    (Filter.Eventually.of_forall (projectedNonneg M b r z))).symm

include k in
theorem posteriorProbability (z : Record d n Y) : IsProbabilityMeasure (posteriorLaw M h r z) := by
  constructor
  rw [posteriorLawEvent M h r z MeasurableSet.univ,setIntegral_univ,
    projectedNormalized M h k,ENNReal.ofReal_one]

theorem posteriorLawMeasurable (r : ℕ) {T : Set (CMatrix (Fin d))} (ht : MeasurableSet T) :
    Measurable (fun z => posteriorLaw M h r z T) := by
  simp_rw [fun z => posteriorLawEvent M h r z ht]
  exact (projectedMeasurable M h r T).ennreal_ofReal

theorem bayesRectangles [NeZero b] {T : Set (CMatrix (Fin d))} (ht : MeasurableSet T)
    {S : Set (Record d n Y)} (hs : MeasurableSet S) :
    (∫ U in randomProjector h ⁻¹' T, ∫ W, experimentBorn M S h k U W ∂rotations b ∂rotations d) =
    ∫ z in S, (posteriorLaw M h r z).real T ∂recordPrior M r := by
  rw [projectedEvent M h k ht hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [measureReal_def,posteriorLawEvent M h r z ht,ENNReal.toReal_ofReal
    (integral_nonneg (projectedNonneg M b r z))]

end
end TrimmedKeyl487
