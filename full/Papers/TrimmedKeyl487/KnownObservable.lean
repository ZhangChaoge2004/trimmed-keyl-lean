import Papers.TrimmedKeyl487.ReadBound
import Papers.TrimmedKeyl487.PauliBin
import Papers.TrimmedKeyl487.FiniteBornLaw

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {d : ℕ} [NeZero d] {A : CMatrix (Fin d)}

omit [NeZero d] in
theorem knownObservableOrder (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) :
    (-1 : CMatrix (Fin d)) ≤ A ∧ A ≤ 1 := by
  have hi := IsSelfAdjoint.le_algebraMap_norm_self A ha
  have lo := IsSelfAdjoint.neg_algebraMap_norm_le_self A ha
  rw [Algebra.algebraMap_eq_smul_one] at hi lo
  have hz : ‖A‖ • (1 : CMatrix (Fin d)) ≤ 1 := by
    simpa only [one_smul] using smul_le_smul_of_nonneg_right hb
      (zero_le_one : (0 : CMatrix (Fin d)) ≤ 1)
  exact ⟨(neg_le_neg hz).trans lo,hi.trans hz⟩

def knownObservablePOVM (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) : POVM Bool (Fin d) where
  effects b := (2:ℂ)⁻¹ • (1 + (outcomeSign b : ℂ) • A)
  pos b := by
    obtain ⟨hl,hu⟩ := knownObservableOrder ha hb
    have h : (1 + (outcomeSign b : ℂ) • A).PosSemidef := by
      rw [← nonneg_iff_posSemidef]
      cases b
      · simpa [outcomeSign] using (neg_le_iff_add_nonneg'.mp hl)
      · simpa [outcomeSign,sub_eq_add_neg] using sub_nonneg.mpr hu
    have hc : (0:ℂ) ≤ (2:ℂ)⁻¹ := by
      have h' : (0:ℂ) ≤ ((↑((2:ℝ)⁻¹)):ℂ) :=
        Complex.nonneg_iff.mpr ⟨show (0:ℝ) ≤ (2:ℝ)⁻¹ by norm_num,rfl⟩
      simpa only [Complex.ofReal_inv,Complex.ofReal_ofNat] using h'
    exact h.smul hc
  sum_eq_one := by simp [outcomeSign]; module

omit [NeZero d] in
theorem knownObservableMean (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (ρ : State (Fin d)) :
    (∫ b, outcomeSign b ∂localLaw (knownObservablePOVM ha hb) ρ) = (ρ.matrix*A).trace.re := by
  rw [localMean]
  have he : ∑ b, (outcomeSign b : ℂ) • (knownObservablePOVM ha hb).effects b = A := by
    simp [knownObservablePOVM,outcomeSign]
    module
  rw [he]

end
end TrimmedKeyl487
