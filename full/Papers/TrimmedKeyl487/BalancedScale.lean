import Papers.TrimmedKeyl487.ScaledBeta

open MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

def balancedScale (s n : ℕ) [NeZero (2*s)] :=
  (sectorDim (rowLabel (2*s) n) (2*s) : ℝ)/sectorDim (rowLabel (2*s) n) s

theorem balancedScalePos (n : ℕ) (hs : 0 < s) : 0 < balancedScale s n := by
  have hb : 0 < sectorDim (rowLabel (2*s) n) s :=
    (sectorDimPositive _ _).mpr ((gridFitsIff _ _).mp fun p => (rowHeight p).trans_le hs)
  exact div_pos (Nat.cast_pos.mpr (sectorDimensionPos _)) (Nat.cast_pos.mpr hb)

theorem balancedCancel (n : ℕ) (hs : 0 < s) :
    balancedScale s n * betaRatio s s n 0 = 1 := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have he : (s:ℝ)+s = ((2*s:ℕ):ℝ) := by push_cast; ring
  rw [betaRatioProd hs' hs',he,← rowFraction n (show s ≤ 2*s by omega)]
  have h := balancedScalePos n hs
  rw [← inv_div]
  exact mul_inv_cancel₀ h.ne'

end
end TrimmedKeyl487
