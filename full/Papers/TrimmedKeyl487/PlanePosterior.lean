import Papers.TrimmedKeyl487.FrameLikelihood

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {d n b r : ℕ} (a : Diagram d n) (E : CMatrix (RepIndex a))

def planePosterior (b r : ℕ) (P : CMatrix (Fin d)) : ℝ :=
  if 0 < sectorDim a r ∧ 0 < E.trace.re then
    ((sectorDim a d : ℝ) / sectorDim a b) * (planeScore a E P / E.trace.re)
  else 1

def framePosterior (h : b ≤ d) (r : ℕ) (U : Rotation d) :=
  planePosterior a E b r (randomProjector h U)

theorem marginalPositive (hr : 0 < r) :
    0 < marginalDensity a E r ↔ 0 < sectorDim a r ∧ 0 < E.trace.re := by
  have hd := sectorDimensionPos a
  unfold marginalDensity
  constructor
  · intro hp
    have h : 0 < sectorDim a r := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hp
    exact ⟨h,pos_of_mul_pos_right hp (by positivity)⟩
  · rintro ⟨hc,he⟩
    positivity

theorem supportedOuter (k : r ≤ b) (hp : 0 < sectorDim a r) : 0 < sectorDim a b :=
  (sectorDimPositive a b).mpr (((sectorDimPositive a r).mp hp).trans k)

theorem posteriorPositiveFormula (h : b ≤ d) (k : r ≤ b) (hr : 0 < r)
    (hp : 0 < marginalDensity a E r) :
    0 < sectorDim a b ∧ 0 < E.trace.re ∧ ∀ U : Rotation d,
      framePosterior a E h r U = ((sectorDim a d : ℝ) / sectorDim a b) *
        (planeScore a E (randomProjector h U) / E.trace.re) := by
  have hc := (marginalPositive a E hr).mp hp
  exact ⟨supportedOuter a k hc.1,hc.2,fun _ => ite_eq_left hc⟩

theorem posteriorContinuous (b r : ℕ) : Continuous (planePosterior a E b r) := by
  unfold planePosterior
  by_cases h : 0 < sectorDim a r ∧ 0 < E.trace.re
  · simp only [ite_eq_left h]
    exact continuous_const.mul ((scoreContinuous a E).div_const _)
  · simp only [ite_eq_right h]
    exact continuous_const

theorem framePosteriorContinuous (h : b ≤ d) (r : ℕ) :
    Continuous (framePosterior a E h r) :=
  (posteriorContinuous a E b r).comp (outerContinuous h)

theorem framePosteriorNonneg (he : E.PosSemidef) (h : b ≤ d) (r : ℕ) (U : Rotation d) :
    0 ≤ framePosterior a E h r U := by
  unfold framePosterior planePosterior
  split
  · rename_i hc
    exact mul_nonneg (by positivity) (div_nonneg
      (scoreNonneg a E he (posSemidef_self_mul_conjTranspose _)) hc.2.le)
  · exact zero_le_one

theorem posteriorIntegral [NeZero d] (h : b ≤ d) (k : r ≤ b) :
    (∫ U, framePosterior a E h r U ∂rotations d) = 1 := by
  unfold framePosterior planePosterior
  by_cases hc : 0 < sectorDim a r ∧ 0 < E.trace.re
  · have hb : (sectorDim a b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (supportedOuter a k hc.1).ne'
    have hd : (sectorDim a d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (sectorDimensionPos a).ne'
    have he := hc.2.ne'
    simp only [ite_eq_left hc]
    rw [integral_const_mul,integral_div,outerScore]
    field_simp
  · simp [hc]

theorem posteriorFactor [NeZero b] (he : E.PosSemidef) (h : b ≤ d) (k : r ≤ b)
    (U : Rotation d) :
    marginalDensity a E r * framePosterior a E h r U = averagedLikelihood a E h k U := by
  rw [innerLikelihood]
  unfold marginalDensity framePosterior planePosterior
  split
  · rename_i hc
    have hb : (sectorDim a b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (supportedOuter a k hc.1).ne'
    have hd : (sectorDim a d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (sectorDimensionPos a).ne'
    have ht := hc.2.ne'
    field_simp
  · rename_i hc
    by_cases hr : 0 < sectorDim a r
    · have hz := zeroTraceRe he (le_of_not_gt fun ht => hc ⟨hr,ht⟩)
      simp [hz,planeScore]
    · simp [Nat.eq_zero_of_not_pos hr]

theorem posteriorOnRecords [NeZero d] [NeZero b] {Y : Type} [MeasurableSpace Y]
    (M : GeneralPOVM Y (Word d n)) (y : Y) (h : b ≤ d) (k : r ≤ b) :
    let B := schurDensity M a y
    let g := framePosterior a B h r
    let p := marginalDensity a B r
    0 ≤ p ∧ Continuous g ∧ (∀ U, 0 ≤ g U) ∧
    (∫ U, g U ∂rotations d) = 1 ∧
    (∀ U, p * g U = averagedLikelihood a B h k U) ∧
    (∫ U, averagedLikelihood a B h k U ∂rotations d) = p :=
  ⟨marginalNonneg a _ (densityPositive M a y) r,framePosteriorContinuous a _ h r,
   framePosteriorNonneg a _ (densityPositive M a y) h r,posteriorIntegral a _ h k,
   posteriorFactor a _ (densityPositive M a y) h k,averagedMarginal a _ h k⟩

end
end TrimmedKeyl487
