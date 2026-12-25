import Papers.TrimmedKeyl487.BornMeasure
import Papers.TrimmedKeyl487.BornQuery
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open QIT QIT.TensorPower Matrix MeasureTheory Set ProbabilityTheory
open scoped ENNReal Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {m f r n : ℕ} (M : GeneralPOVM Y (Word m n))

def stateBorn {ρ : CMatrix (Fin m)} (hp : ρ.PosSemidef) :=
  bornMeasure M (tensorPowMatrix_posSemidef hp n)

theorem stateBornValue {ρ : CMatrix (Fin m)} (hp : ρ.PosSemidef) {S : Set Y}
    (hs : MeasurableSet S) :
    stateBorn M hp S = ENNReal.ofReal (M.effect S * tensorPowMatrix ρ n).trace.re :=
  bornValue _ _ hs

theorem stateBornProb {ρ : CMatrix (Fin m)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    IsProbabilityMeasure (stateBorn M hp) := bornProb _ _ (densityCopies hp ht n).2

theorem forgetSchur {ρ : CMatrix (Fin m)} (hp : ρ.PosSemidef) :
    (stateBorn (schurRefinement M) hp).map Prod.snd = stateBorn M hp := by
  ext S hs
  rw [Measure.map_apply measurable_snd hs,stateBornValue _ hp (measurable_snd hs),
    refinedMarginal M hp.isHermitian hs,stateBornValue M hp hs]

variable [NeZero m] (t : f < m) (k : r ≤ f) (hr : 0 < r)

def plantedRecords : Kernel (CMatrix (Fin m) × Rotation f) (Record m n Y) :=
  bornKernel (schurRefinement M) (copiesMeas (plantedStateMeasurable k t) n)
    (fun p => tensorPowMatrix_posSemidef (plantedStateProperties k t hr p).1 n)

theorem recordsMarkov : IsMarkovKernel (plantedRecords M t k hr) :=
  ⟨fun p => stateBornProb (schurRefinement M) (plantedStateProperties k t hr p).1
    (plantedStateProperties k t hr p).2.1⟩

attribute [instance] recordsMarkov

theorem recordsForget (p : CMatrix (Fin m) × Rotation f) :
    (plantedRecords M t k hr p).map Prod.snd =
      stateBorn M (plantedStateProperties k t hr p).1 :=
  forgetSchur M (plantedStateProperties k t hr p).1

theorem recordsValue (p : CMatrix (Fin m) × Rotation f) {S : Set (Record m n Y)}
    (hs : MeasurableSet S) :
    plantedRecords M t k hr p S = ENNReal.ofReal ((schurRefinement M).effect S *
      tensorPowMatrix (plantedState k t p) n).trace.re :=
  stateBornValue (schurRefinement M) (plantedStateProperties k t hr p).1 hs

theorem recordsReal (p : CMatrix (Fin m) × Rotation f) {S : Set (Record m n Y)}
    (hs : MeasurableSet S) :
    (plantedRecords M t k hr p).real S = ((schurRefinement M).effect S *
      tensorPowMatrix (plantedState k t p) n).trace.re :=
  bornReal (schurRefinement M) (tensorPowMatrix_posSemidef (plantedStateProperties k t hr p).1 n) hs

variable [NeZero f]

theorem recordsAverage (X : CMatrix (Fin m)) {S : Set (Record m n Y)} (hs : MeasurableSet S) :
    (∫⁻ W, plantedRecords M t k hr (X,W) S ∂rotations f) = plantedRecordProb M t k S X := by
  have hm : Measurable (fun W => (plantedRecords M t k hr (X,W)).real S) :=
    ((Kernel.measurable_coe _ hs).comp (measurable_const.prodMk measurable_id)).ennreal_toReal
  have hi : Integrable (fun W => (plantedRecords M t k hr (X,W)).real S) (rotations f) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun W => by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  unfold plantedRecordProb
  simp_rw [← fun W => recordsReal M t k hr (X,W) hs]
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => measureReal_nonneg)]
  exact lintegral_congr fun W => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

end
end TrimmedKeyl487
