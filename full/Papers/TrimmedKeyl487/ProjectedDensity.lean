import Papers.TrimmedKeyl487.RecordBayes

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {Y : Type} [MeasurableSpace Y] {d n b r : ℕ}
  (M : GeneralPOVM Y (Word d n)) (h : b ≤ d) (k : r ≤ b)

def projectedDensity (b r : ℕ) (z : Record d n Y) (P : CMatrix (Fin d)) :=
  max 0 (planePosterior z.1 (schurDensity M z.1 z.2) b r P)

theorem projectedNonneg (b r : ℕ) (z : Record d n Y) (P : CMatrix (Fin d)) :
    0 ≤ projectedDensity M b r z P := le_max_left _ _

theorem projectedContinuous (b r : ℕ) (z : Record d n Y) :
    Continuous (projectedDensity M b r z) :=
  continuous_const.max (posteriorContinuous z.1 _ b r)

theorem projectedFrame (r : ℕ) (z : Record d n Y) (U : Rotation d) :
    projectedDensity M b r z (randomProjector h U) = posteriorDensity M h r z U :=
  max_eq_right (posteriorDensityNonneg M h r z U)

theorem projectedSliceJoint (b r : ℕ) (a : Diagram d n) :
    Measurable (fun p : Y × CMatrix (Fin d) => projectedDensity M b r (a,p.1) p.2) := by
  have he : Measurable (fun p : Y × CMatrix (Fin d) => schurDensity M a p.1) :=
    (densityMeasurable M a).comp measurable_fst
  have ht : Measurable (fun p : Y × CMatrix (Fin d) => (schurDensity M a p.1).trace.re) :=
    (realTrace _).continuous_of_finiteDimensional.measurable.comp he
  have hp : Measurable (fun p : Y × CMatrix (Fin d) => repAction a p.2) :=
    (repContinuous a).measurable.comp measurable_snd
  have elem (i j : RepIndex a) : Continuous (fun X : CMatrix (RepIndex a) => X i j) := by
    fun_prop
  have hs : Measurable (fun p : Y × CMatrix (Fin d) => planeScore a (schurDensity M a p.1) p.2) := by
    unfold planeScore
    refine Complex.continuous_re.measurable.comp (f:=fun p : Y × CMatrix (Fin d) =>
      (schurDensity M a p.1 * repAction a p.2).trace) ?_
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    exact ((elem i j).measurable.comp he).mul ((elem j i).measurable.comp hp)
  have hm : MeasurableSet {p : Y × CMatrix (Fin d) |
      0 < sectorDim a r ∧ 0 < (schurDensity M a p.1).trace.re} := by
    by_cases ha : 0 < sectorDim a r
    · simp only [ha,true_and]
      exact measurableSet_lt measurable_const ht
    · simp [ha]
  have hm' : Measurable (fun p : Y × CMatrix (Fin d) =>
      ((sectorDim a d : ℝ) / sectorDim a b) * (planeScore a (schurDensity M a p.1) p.2 /
        (schurDensity M a p.1).trace.re)) :=
    (hs.div ht).const_mul _
  change Measurable (fun p : Y × CMatrix (Fin d) => max 0
    (if 0 < sectorDim a r ∧ 0 < (schurDensity M a p.1).trace.re then
      ((sectorDim a d : ℝ) / sectorDim a b) * (planeScore a (schurDensity M a p.1) p.2 /
        (schurDensity M a p.1).trace.re) else 1))
  exact measurable_const.max (Measurable.ite hm hm' measurable_const)

private theorem jointOfSlices {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable α] [MeasurableSingletonClass α]
    (f : (α × β) × γ → ℝ)
    (hf : ∀ a, Measurable (fun p : β × γ => f ((a,p.1),p.2))) : Measurable f := by
  have ha : Measurable (fun p : α × β × γ => f ((p.1,p.2.1),p.2.2)) :=
    measurable_from_prod_countable_right hf
  have hg : Measurable (fun p : (α × β) × γ => (p.1.1,p.1.2,p.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact ha.comp hg

theorem projectedJoint (b r : ℕ) :
    Measurable (fun p : Record d n Y × CMatrix (Fin d) => projectedDensity M b r p.1 p.2) :=
  jointOfSlices (fun p : Record d n Y × CMatrix (Fin d) => projectedDensity M b r p.1 p.2)
    (projectedSliceJoint M b r)

variable [NeZero d]

def planeHaar (h : b ≤ d) : Measure (CMatrix (Fin d)) :=
  (rotations d).map (randomProjector h)

instance planeHaarProbability (h : b ≤ d) : IsProbabilityMeasure (planeHaar h) := by
  constructor
  rw [planeHaar,Measure.map_apply (outerContinuous h).measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

theorem projectedIntegral (r : ℕ) (z : Record d n Y) {T : Set (CMatrix (Fin d))}
    (ht : MeasurableSet T) :
    (∫ P in T, projectedDensity M b r z P ∂planeHaar h) =
      posteriorMass M h r (randomProjector h ⁻¹' T) z := by
  rw [planeHaar,setIntegral_map ht (projectedContinuous M b r z).aestronglyMeasurable
    (outerContinuous h).aemeasurable,posteriorMass]
  simp_rw [projectedFrame]

include k in
theorem projectedNormalized (z : Record d n Y) :
    (∫ P, projectedDensity M b r z P ∂planeHaar h) = 1 := by
  have he := projectedIntegral M h r z MeasurableSet.univ
  rw [setIntegral_univ,Set.preimage_univ,posteriorMass,setIntegral_univ] at he
  exact he.trans (posteriorIntegral _ _ h k)

theorem projectedMeasurable (r : ℕ) (T : Set (CMatrix (Fin d))) :
    Measurable (fun z => ∫ P in T, projectedDensity M b r z P ∂planeHaar h) :=
  (projectedJoint M b r).stronglyMeasurable.integral_prod_right'.measurable

theorem projectedSecond (r : ℕ) (z : Record d n Y) :
    (∫ P, (projectedDensity M b r z P)^2 ∂planeHaar h) =
      ∫ U, (posteriorDensity M h r z U)^2 ∂rotations d := by
  have hc : Continuous (fun P => (projectedDensity M b r z P)^2) := (projectedContinuous M b r z).pow 2
  rw [planeHaar,integral_map (outerContinuous h).aemeasurable hc.aestronglyMeasurable]
  simp_rw [projectedFrame]

theorem projectedEvent [NeZero b] {T : Set (CMatrix (Fin d))} (ht : MeasurableSet T)
    {S : Set (Record d n Y)} (hs : MeasurableSet S) :
    (∫ U in randomProjector h ⁻¹' T, ∫ W, experimentBorn M S h k U W ∂rotations b ∂rotations d) =
    ∫ z in S, ∫ P in T, projectedDensity M b r z P ∂planeHaar h ∂recordPrior M r := by
  simp_rw [fun z => projectedIntegral M h r z ht]
  exact posteriorEvent M h k _ hs

end
end TrimmedKeyl487
