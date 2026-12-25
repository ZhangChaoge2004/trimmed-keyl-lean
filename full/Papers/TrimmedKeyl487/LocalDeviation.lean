import Papers.TrimmedKeyl487.LocalMGF
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace TrimmedKeyl487
noncomputable section
variable {Y : Type} [MeasurableSpace Y] {N M : ℕ} {ε δ : ℝ}

def localAverage (X : Y → ℝ) (z : Fin N → Y) := (∑ j, X (z j)) / (N:ℝ)

theorem localDeviation (μ : Measure Y) [IsProbabilityMeasure μ] (X : Y → ℝ)
    (hm : Measurable X) (hb : ∀ y, |X y| ≤ 1) (hn : 0 < N) (he : 0 < ε) :
    (Measure.pi (fun _ : Fin N => μ)).real
      {z | ε < |localAverage X z - ∫ y, X y ∂μ|} ≤ 2 * Real.exp (-(N:ℝ)*ε^2/2) := by
  let ν := Measure.pi (fun _ : Fin N => μ)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let S := centeredSample (N:=N) μ X
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have h : HasSubgaussianMGF S N ν := localMGF μ X hm hb N
  have ht : 0 ≤ (N:ℝ)*ε := by positivity
  have hd : -((N:ℝ)*ε)^2/(2*((N:ℝ≥0):ℝ)) = -(N:ℝ)*ε^2/2 := by
    push_cast
    field_simp
  have h1 := h.measure_ge_le ht
  have h2 := h.neg.measure_ge_le ht
  rw [hd] at h1 h2
  refine le_trans (measureReal_mono (μ:=ν) (s₂:={z | (N:ℝ)*ε ≤ S z} ∪
    {z | (N:ℝ)*ε ≤ (-S) z}) ?_) ?_
  · intro z hz
    change ε < |localAverage X z - ∫ y, X y ∂μ| at hz
    have heq : S z = (N:ℝ) * (localAverage X z - ∫ y, X y ∂μ) := by
      simp only [S,centeredSample,localAverage,Finset.sum_sub_distrib,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    change (N:ℝ)*ε ≤ S z ∨ (N:ℝ)*ε ≤ -S z
    rw [heq]
    rcases lt_abs.mp hz with hz | hz
    · exact Or.inl (mul_le_mul_of_nonneg_left hz.le hp.le)
    · right
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  · rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add h1 h2)

end
end TrimmedKeyl487
