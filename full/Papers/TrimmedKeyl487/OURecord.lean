import Papers.TrimmedKeyl487.LiftedWeight

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {m f r n : ℕ} {Y : Type} [MeasurableSpace Y] {α B : ℝ}

theorem realMixMeasurable (m : ℕ) (a b : ℝ) :
    Measurable (mixInput (E := CMatrix (Fin m)) a b) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact (measurable_fst.eval_matrix.const_smul a).add (measurable_snd.eval_matrix.const_smul b)

theorem gueOuBounded {h : CMatrix (Fin m) → ℝ} (hh : BoundedWeight h B) (α : ℝ) :
    BoundedWeight (ouWeight (gueLaw m) α h) B :=
  weightProdMean (weightComp hh (realMixMeasurable m α (Real.sqrt (1-α^2)))) (gueLaw m)

theorem gueOuMass {h : CMatrix (Fin m) → ℝ} (hh : BoundedWeight h B) (ha : 0 ≤ α) (hu : α ≤ 1) :
    (∫ X, ouWeight (gueLaw m) α h X ∂gueLaw m) = ∫ X, h X ∂gueLaw m := by
  let b := Real.sqrt (1-α^2)
  have he : α^2 + b^2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-α^2)]
    ring
  have hi := weightIntegrable (weightComp hh (realMixMeasurable m α b)) ((gueLaw m).prod (gueLaw m))
  conv_rhs => rw [← gueMixLaw m α b he]
  rw [integral_map (realMixMeasurable m α b).aemeasurable hh.meas.aestronglyMeasurable,
    integral_prod _ hi]
  rfl

variable (M : GeneralPOVM Y (Word m n)) (t : f < m)

def ouPosterior (r : ℕ) (α : ℝ) (z : Record m n Y) :=
  ouWeight (gueLaw m) α (liftedWeight M t r z)

theorem averagedJoint {A C : Type} [MeasurableSpace A] [MeasurableSpace C]
    {g : A → C → ℝ} {u : C × C → C} (μ : Measure C) [IsProbabilityMeasure μ]
    (hg : Measurable (fun p : A × C => g p.1 p.2)) (hu : Measurable u) :
    Measurable (fun p : A × C => ∫ z, g p.1 (u (p.2,z)) ∂μ) := by
  have hj : Measurable (fun p : (A × C) × C => g p.1.1 (u (p.1.2,p.2))) :=
    hg.comp (measurable_fst.fst.prodMk (hu.comp (measurable_fst.snd.prodMk measurable_snd)))
  exact hj.stronglyMeasurable.integral_prod_right'.measurable

theorem ouMatrixJoint {A : Type} [MeasurableSpace A] (g : A → CMatrix (Fin m) → ℝ)
    (hg : Measurable (fun p : A × CMatrix (Fin m) => g p.1 p.2)) (α : ℝ) :
    Measurable (fun p : A × CMatrix (Fin m) => ouWeight (gueLaw m) α (g p.1) p.2) :=
  averagedJoint (g := g) (gueLaw m) hg (realMixMeasurable m α (Real.sqrt (1-α^2)))

theorem ouPosteriorJoint (r : ℕ) (α : ℝ) :
    Measurable (fun p : Record m n Y × CMatrix (Fin m) => ouPosterior M t r α p.1 p.2) :=
  ouMatrixJoint (liftedWeight M t r) (liftedWeightJoint M t r) α

def ouRecordEntropy (r : ℕ) (α : ℝ) (z : Record m n Y) :=
  weightEntropy (gueLaw m) (ouPosterior M t r α z)

set_option maxHeartbeats 900000 in
theorem ouRecordMeasurable (r : ℕ) (α : ℝ) : Measurable (ouRecordEntropy M t r α) := by
  have hg := Real.continuous_mul_log.measurable.comp (ouPosteriorJoint M t r α)
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

variable [NeZero m]

theorem ouPosteriorMass (k : r ≤ f) (z : Record m n Y) (ha : 0 ≤ α) (hu : α ≤ 1) :
    (∫ X, ouPosterior M t r α z X ∂gueLaw m) = 1 :=
  (gueOuMass (liftedWeightBounded M t r z) ha hu).trans (liftedWeightMass M t k z)

theorem ouRecordNonneg (k : r ≤ f) (ha : 0 ≤ α) (hu : α ≤ 1) (z : Record m n Y) :
    0 ≤ ouRecordEntropy M t r α z :=
  weightEntropyNonneg (gueOuBounded (liftedWeightBounded M t r z) α)
    (ouPosteriorMass M t k z ha hu)

theorem ouRecordUpper (k : r ≤ f) (ha : 0 ≤ α) (hu : α ≤ 1) (z : Record m n Y) :
    ouRecordEntropy M t r α z ≤ α^2 * logSecond M t.le r z := by
  obtain ⟨h1,h2⟩ := gueOU m (liftedWeightBounded M t r z) (liftedWeightMass M t k z) ha hu
  rw [liftedWeightSecond M t r z] at h2
  exact h1.trans h2

end
end TrimmedKeyl487
