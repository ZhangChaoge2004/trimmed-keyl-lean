import Papers.TrimmedKeyl487.PlantedRecords
import Mathlib.Probability.Kernel.Composition.MeasureComp

open QIT QIT.TensorPower Matrix MeasureTheory Set ProbabilityTheory
open scoped ENNReal Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {Y A B : Type} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
  {d m f r n : ℕ} (h : m ≤ d) (M : GeneralPOVM Y (Word d n))

theorem restrictStateBorn {ρ : CMatrix (Fin m)} (hp : ρ.PosSemidef) :
    stateBorn (restrictPOVM h M) hp = stateBorn M (zeroPadPositive h hp) := by
  ext S hs
  rw [stateBornValue _ hp hs,restrictBorn,stateBornValue M _ hs]

theorem bindPush {v : A → Y} (hv : Measurable v) (μ : Measure A) (K : Kernel Y B) :
    K ∘ₘ μ.map v = (K.comap v hv) ∘ₘ μ := by
  unfold Measure.bind
  rw [Measure.map_map K.measurable hv]
  rfl

variable [NeZero m] (t : f < m) (k : r ≤ f) (hr : 0 < r)

theorem paddedRecords (p : CMatrix (Fin m) × Rotation f) :
    (plantedRecords (restrictPOVM h M) t k hr p).map Prod.snd =
      stateBorn M (zeroPadPositive h (plantedStateProperties k t hr p).1) := by
  rw [recordsForget,restrictStateBorn]

theorem paddedOutput (p : CMatrix (Fin m) × Rotation f) (K : Kernel Y B) :
    (K.comap (Prod.snd : Record m n Y → Y) (by fun_prop)) ∘ₘ plantedRecords (restrictPOVM h M) t k hr p =
      K ∘ₘ stateBorn M (zeroPadPositive h (plantedStateProperties k t hr p).1) := by
  exact (bindPush (v := (Prod.snd : Record m n Y → Y)) measurable_snd _ K).symm.trans
    (congrArg (fun μ => K ∘ₘ μ) (paddedRecords h M t k hr p))

theorem paddedDecoder (p : CMatrix (Fin m) × Rotation f) (K : Kernel (Y × A) B) (a : A) :
    (K.comap (fun p : Record m n Y × A => (p.1.2,p.2))
      (by fun_prop)).sectL a ∘ₘ
        plantedRecords (restrictPOVM h M) t k hr p =
      K.sectL a ∘ₘ stateBorn M (zeroPadPositive h (plantedStateProperties k t hr p).1) :=
  paddedOutput h M t k hr p (K.sectL a)

end
end TrimmedKeyl487
