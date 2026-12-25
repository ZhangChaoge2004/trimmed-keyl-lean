import Papers.TrimmedKeyl487.GaussianEntropy
import Papers.TrimmedKeyl487.PosteriorBudget
import Papers.TrimmedKeyl487.TopHaar

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m f r n : ℕ} {Y : Type} [MeasurableSpace Y]

theorem planeScoreLeTrace (a : Diagram m n) {E : CMatrix (RepIndex a)} (he : E.PosSemidef)
    {P : CMatrix (Fin m)} (hp : isPlane f P) : planeScore a E P ≤ E.trace.re := by
  let Q := repAction a P
  have hq : Qᴴ = Q := by
    unfold Q repAction
    rw [← modelStar,hp.1.eq]
  have hq2 : Q * Q = Q := by
    unfold Q repAction
    rw [← modelMul,hp.2.1]
  have hc := posSemidef_self_mul_conjTranspose (1-Q)
  rw [conjTranspose_sub,conjTranspose_one,hq,
    show (1-Q)*(1-Q) = 1-Q from (show IsIdempotentElem Q from hq2).one_sub] at hc
  have h := (Complex.nonneg_iff.mp (positivePair he hc)).1
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re] at h
  exact sub_nonneg.mp h

variable (M : GeneralPOVM Y (Word m n)) (t : f < m)

def liftedWeight (r : ℕ) (z : Record m n Y) (X : CMatrix (Fin m)) :=
  projectedDensity M f r z (topPlane t X)

theorem measurableInSecond {A C D : Type} [MeasurableSpace A] [MeasurableSpace C]
    [MeasurableSpace D] {g : A → C → ℝ} {v : D → C}
    (hg : Measurable (fun p : A × C => g p.1 p.2)) (hv : Measurable v) :
    Measurable (fun p : A × D => g p.1 (v p.2)) :=
  hg.comp (measurable_fst.prodMk (hv.comp measurable_snd))

theorem liftedWeightJoint (r : ℕ) :
    Measurable (fun p : Record m n Y × CMatrix (Fin m) => liftedWeight M t r p.1 p.2) :=
  measurableInSecond (g := projectedDensity M f r) (projectedJoint M f r) (topMeasurable t)

theorem liftedWeightLe (r : ℕ) (z : Record m n Y) (X : CMatrix (Fin m)) :
    liftedWeight M t r z X ≤ max 1 ((sectorDim z.1 m : ℝ) / sectorDim z.1 f) := by
  unfold liftedWeight projectedDensity planePosterior
  refine max_le (zero_le_one.trans (le_max_left _ _)) ?_
  split
  · rename_i h
    have he := planeScoreLeTrace z.1 (densityPositive M z.1 z.2) (topIsPlane t X)
    have hu := (div_le_one h.2).mpr he
    exact (mul_le_of_le_one_right (by positivity) hu).trans (le_max_right _ _)
  · exact le_max_left _ _

theorem liftedWeightBounded (r : ℕ) (z : Record m n Y) :
    BoundedWeight (liftedWeight M t r z) (max 1 ((sectorDim z.1 m : ℝ) / sectorDim z.1 f)) :=
  ⟨(projectedContinuous M f r z).measurable.comp (topMeasurable t),
    fun X => projectedNonneg M f r z (topPlane t X),liftedWeightLe M t r z⟩

theorem liftedWeightRatio (hr : 0 < r) :
    ∀ᵐ z ∂recordPrior M r, ∀ X, liftedWeight M t r z X ≤
      (sectorDim z.1 m : ℝ) / sectorDim z.1 f := by
  filter_upwards [priorSupport M r] with z hz X
  have hp := (marginalPositive z.1 (schurDensity M z.1 z.2) hr).mp hz
  have he := planeScoreLeTrace z.1 (densityPositive M z.1 z.2) (topIsPlane t X)
  unfold liftedWeight projectedDensity planePosterior
  rw [ite_eq_left hp]
  exact max_le (by positivity) (mul_le_of_le_one_right (by positivity) ((div_le_one hp.2).mpr he))

variable [NeZero m]

theorem liftedWeightMass (k : r ≤ f) (z : Record m n Y) :
    (∫ X, liftedWeight M t r z X ∂gueLaw m) = 1 := by
  have h := projectedNormalized M t.le k z
  rw [← topHaar t,integral_map (topMeasurable t).aemeasurable
    (projectedContinuous M f r z).aestronglyMeasurable] at h
  exact h

theorem liftedWeightSecond (r : ℕ) (z : Record m n Y) :
    (∫ X, liftedWeight M t r z X ^ 2 ∂gueLaw m) =
      ∫ P, projectedDensity M f r z P ^ 2 ∂planeHaar t.le := by
  rw [← topHaar t,integral_map (f := fun P => projectedDensity M f r z P ^ 2)
    (topMeasurable t).aemeasurable ((projectedContinuous M f r z).pow 2).aestronglyMeasurable]
  rfl

end
end TrimmedKeyl487
