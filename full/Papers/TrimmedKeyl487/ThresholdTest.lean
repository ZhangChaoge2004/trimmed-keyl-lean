import Papers.TrimmedKeyl487.Unobserved
import Papers.TrimmedKeyl487.PlantedTest

open QIT MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} [NeZero d] {A : Type} [MeasurableSpace A] {δ ε : ℝ}

theorem nullHitCost (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A (Fin d → ℝ)) [IsMarkovKernel K]
    (hq : (ν ⊗ₘ K).real (Prod.snd ⁻¹' crosses ε (Fin d)) ≤ 2*(1/65536)*δ) :
    (((uniformOn univ).prod ν) ⊗ₘ Kernel.prodMkLeft (Fin d) K).real (pickEvent ε A (Fin d)) ≤
      δ/(32768*d) := by
  have hh := independentHitReal ν ε K
  rw [Fintype.card_fin] at hh
  exact hh.trans ((div_le_div_of_nonneg_right hq (Nat.cast_nonneg d)).trans_eq (by ring))

theorem hitRateLower (hu : δ ≤ 1/3) :
    1/128 < 3/256 - 2*(1/65536)*δ := by linarith

theorem thresholdTest {f n r : ℕ} {Y : Type} [MeasurableSpace Y]
    (M : GeneralPOVM Y (Word (2*f) n)) (hr : 0 < r) (hk : 2*r ≤ f)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (K : Kernel (Record (2*f) n Y × (Fin d → CMatrix (Fin (2*f)))) (Fin d → ℝ))
    [IsMarkovKernel K]
    (hp : 3/256 - 2*(1/65536)*δ ≤
      (plantedLaw (Fin d) M (show f < 2*f by omega) r (256*ε) ⊗ₘ Kernel.prodMkLeft (Fin d) K).real
        (pickEvent ε _ (Fin d)))
    (hq : (((recordPrior M r).prod (Measure.pi (fun _ : Fin d => gueLaw (2*f)))) ⊗ₘ K).real
      (Prod.snd ⁻¹' crosses ε (Fin d)) ≤ 2*(1/65536)*δ) :
    Real.log (2*d/δ)/128 ≤ 2 * (256*ε)^2 / f * ((n : ℝ)*r + n*((n : ℝ)-1)/r) := by
  let : NeZero f := ⟨by omega⟩
  let : NeZero (2*f) := ⟨by omega⟩
  let := marginalProbability M (show f ≤ 2*f by omega) (show r ≤ f by omega) hr
  exact plantedTestCost M hr hk he hs hd hu (Kernel.prodMkLeft (Fin d) K)
    (pickEventMeas ε _ (Fin d)) ((hitRateLower hu).le.trans hp) (nullHitCost _ K hq)

end
end TrimmedKeyl487
