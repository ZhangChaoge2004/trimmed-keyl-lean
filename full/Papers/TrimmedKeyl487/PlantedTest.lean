import Papers.TrimmedKeyl487.RandomizedCost
import Papers.TrimmedKeyl487.BornExperiments

open QIT MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

section
variable {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {M : ℕ} {δ : ℝ}

theorem eventBinaryCost {S : Set Ω} (hs : MeasurableSet S) (hm : 1 ≤ M)
    (hd : 0 < δ) (hu : δ ≤ 1/3) (hp : 1/128 ≤ P.real S) (hq : Q.real S ≤ δ/(32768*M)) :
    ENNReal.ofReal (Real.log (2*M/δ)/128) ≤ klDiv P Q := by
  classical
  let f : Ω → Bool := S.piecewise (fun _ => true) (fun _ => false)
  have hf : Measurable f := Measurable.piecewise hs measurable_const measurable_const
  have hc : f ⁻¹' {true} = S := by
    ext x
    by_cases hx : x ∈ S <;> simp [f,Set.piecewise,hx]
  have hr (μ : Measure Ω) : (Kernel.deterministic f hf ∘ₘ μ).real {true} = μ.real S := by
    rw [Measure.deterministic_comp_eq_map hf,measureReal_def,
      Measure.map_apply hf (measurableSet_singleton _),hc]
    rfl
  apply randomizedBinaryCost P Q (Kernel.deterministic f hf) hm hd hu
  · rwa [hr]
  · rwa [hr]

theorem postprocessCost (κ : Kernel Ω B) [IsMarkovKernel κ] {S : Set (Ω × B)}
    (hs : MeasurableSet S) (hm : 1 ≤ M) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hp : 1/128 ≤ (P ⊗ₘ κ).real S) (hq : (Q ⊗ₘ κ).real S ≤ δ/(32768*M)) :
    ENNReal.ofReal (Real.log (2*M/δ)/128) ≤ klDiv P Q := by
  have h := eventBinaryCost _ _ hs hm hd hu hp hq
  rwa [klDiv_compProd_left] at h

end

theorem plantedTestCost {f n r d : ℕ} [NeZero d] {Y B : Type}
    [MeasurableSpace Y] [MeasurableSpace B] {δ ε : ℝ} (M : GeneralPOVM Y (Word (2*f) n))
    (hr : 0 < r) (hk : 2*r ≤ f) (he : 0 < ε) (hs : ε ≤ 1/1024)
    (hd : 0 < δ) (hu : δ ≤ 1/3)
    (κ : Kernel (Fin d × Record (2*f) n Y × (Fin d → CMatrix (Fin (2*f)))) B)
    [IsMarkovKernel κ] {S : Set ((Fin d × Record (2*f) n Y × (Fin d → CMatrix (Fin (2*f)))) × B)}
    (hS : MeasurableSet S)
    (hp : 1/128 ≤ (plantedLaw (Fin d) M (show f < 2*f by omega) r (256*ε) ⊗ₘ κ).real S)
    (hq : (independentLaw (Fin d) M r ⊗ₘ κ).real S ≤ δ/(32768*d)) :
    Real.log (2*d/δ)/128 ≤ 2 * (256*ε)^2 / f * ((n : ℝ)*r + n*((n : ℝ)-1)/r) := by
  let : NeZero (2*f) := ⟨by omega⟩
  let : NeZero f := ⟨by omega⟩
  have t : f < 2*f := by omega
  have k : r ≤ f := by omega
  obtain ⟨ha,hb,_⟩ := plantedScale he hs
  obtain ⟨h₁,h₂⟩ := queryLawsProb (Fin d) M t hr k ha.le (hb.trans (by norm_num))
  have h₃ := postprocessCost _ _ κ hS (NeZero.one_le) hd hu hp hq
  have h₄ := h₃.trans (plantedKLBudget (Fin d) M hr hk he hs).2
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast (NeZero.one_le (n := d))
  have hl : 0 < Real.log (2*d/δ) / 128 := div_pos
    (Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))) (by norm_num)
  by_cases hz : 0 ≤ 2 * (256*ε)^2 / f * ((n : ℝ)*r + n*((n : ℝ)-1)/r)
  · exact (ENNReal.ofReal_le_ofReal_iff hz).mp h₄
  · rw [ENNReal.ofReal_of_nonpos (not_le.mp hz).le] at h₄
    exact ((ENNReal.ofReal_pos.mpr hl).not_ge h₄).elim

end
end TrimmedKeyl487
