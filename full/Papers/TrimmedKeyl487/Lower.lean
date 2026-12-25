import Papers.TrimmedKeyl487.PrecisionBound
import Papers.TrimmedKeyl487.GeometricLower

open QIT MeasureTheory
namespace TrimmedKeyl487
noncomputable section

def lowerConstant : ℝ := (10^12 + 10^18 : ℝ)⁻¹

theorem lowerExplicit {Y : Type} [MeasurableSpace Y] {d r a N : ℕ} {F ε δ : ℝ}
    (M : GeneralPOVM Y (Word d N))
    (hdim : 2 ≤ d) (hr : 1 ≤ r) (ha : 1 ≤ a) (hF : 1 ≤ F) (hFd : F ≤ d)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hL : Real.log (2*a) ≤ (1/9:ℝ)*d*min (r:ℝ) F) (hm : fixedSuccess M r a F ε δ) :
    lowerConstant * (Real.log (2*a/δ)/ε^2 +
      min (Real.sqrt (r * F * Real.log (2*a/δ)) / ε)
        ((F * Real.log (2*a/δ) / ε^2)^(2/3:ℝ))) ≤ N := by
  have hp := precisionBound M hdim hr ha hF hFd he hs hd hu hL hm
  have ht := (lowerFromPrecision M hr ha hF hFd he hs hd hu hm
    (by norm_num : (0:ℝ) < 10^12) hp).2
  have hc : max ((10:ℝ)^6 * 10^12) (16*16777216*401) = 10^18 := by norm_num
  rw [hc] at ht
  exact ht

theorem lowerT02 :
    ∃ c cM cε : ℝ, 0 < c ∧ 0 < cM ∧ 0 < cε ∧
    ∀ (d r M N : ℕ) (F ε δ : ℝ), 2 ≤ d → 1 ≤ r → r ≤ d → 1 ≤ M → 1 ≤ F → F ≤ d →
      0 < ε → ε ≤ cε → 0 < δ → δ ≤ 1/3 →
      Real.log (2*M) ≤ cM*d*min (r:ℝ) F →
      ∀ (Y : Type) [MeasurableSpace Y] (E : GeneralPOVM Y (Word d N)),
        fixedSuccess E r M F ε δ →
        c * (Real.log (2*M/δ)/ε^2 +
          min (Real.sqrt (r * F * Real.log (2*M/δ)) / ε)
            ((F * Real.log (2*M/δ) / ε^2)^(2/3:ℝ))) ≤ N := by
  refine ⟨lowerConstant,1/9,1/1024,by unfold lowerConstant; positivity,
    by norm_num,by norm_num,?_⟩
  intro d r M N F ε δ hd hr _ hM hf hfd he hs hδ hu hl Y _ E hm
  exact lowerExplicit E hd hr hM hf hfd he hs hδ hu hl hm

end
end TrimmedKeyl487
