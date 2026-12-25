import Papers.TrimmedKeyl487.RowBudget
import Papers.TrimmedKeyl487.RecordLabels

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {d b r n f : ℕ} {Y : Type} [MeasurableSpace Y]

def logSecond [NeZero d] (M : GeneralPOVM Y (Word d n)) (h : b ≤ d) (r : ℕ)
    (z : Record d n Y) :=
  Real.log (∫ P, projectedDensity M b r z P ^ 2 ∂planeHaar h)

theorem logSecondMeasurable [NeZero d] (M : GeneralPOVM Y (Word d n)) (h : b ≤ d) (r : ℕ) :
    Measurable (logSecond M h r) := by
  have hg : Measurable (fun p : Record d n Y × CMatrix (Fin d) =>
      projectedDensity M b r p.1 p.2 ^ 2) := (projectedJoint M b r).pow_const 2
  exact hg.stronglyMeasurable.integral_prod_right'.measurable.log

theorem logSecondNonneg [NeZero d] (M : GeneralPOVM Y (Word d n)) (h : b ≤ d) (k : r ≤ b)
    (z : Record d n Y) : 0 ≤ logSecond M h r z :=
  Real.log_nonneg (projectedSecondGeOne M h k z)

variable (M : GeneralPOVM Y (Word (2*f) n))

theorem logSecondBound [NeZero (2*f)] (h : f ≤ 2*f) (hr : 0 < r) (hk : 2*r ≤ f) :
    ∀ᵐ z ∂recordPrior M r, logSecond M h r z ≤ 2 / (f : ℝ) * labelCasimir r z.1 := by
  have k : r ≤ f := by omega
  filter_upwards [posteriorSecondBound h k M hr,priorSupport M r] with z hz hp
  have hs := ((marginalPositive z.1 (schurDensity M z.1 z.2) hr).mp hp).1
  have ha := (gridFitsIff z.1 r).mpr ((sectorDimPositive z.1 r).mp hs)
  have he := projectedInverse (k.trans h) z.1 ha
  have hu := hz.2.2
  have hv : (∫ P, projectedDensity M f r z P ^ 2 ∂planeHaar h) ≤
      ((sectorDim (embeddedShape (k.trans h) (projectedShape z.1 ha)) (2*f) : ℝ) /
        sectorDim (embeddedShape (k.trans h) (projectedShape z.1 ha)) f)^2 *
        squareMax (embeddedShape (k.trans h) (projectedShape z.1 ha)) f := by
    rw [he]
    exact hu
  rw [labelCasimir,dite_eq_left ha]
  exact squareLogBudget (by omega) hk (k.trans h) (projectedShape z.1 ha) hz.2.1 hv

theorem posteriorBudgetAux [NeZero (2*f)] (h : f ≤ 2*f) (hr : 0 < r) (hk : 2*r ≤ f) :
    Integrable (logSecond M h r) (recordPrior M r) ∧
    (∫ z, logSecond M h r z ∂recordPrior M r) ≤
      2 / (f : ℝ) * ((n : ℝ)*r + n*((n : ℝ)-1)/r) := by
  let : NeZero f := ⟨by omega⟩
  have k : r ≤ f := by omega
  have hu := logSecondBound M h hr hk
  have hi := (recordLabelIntegrable M h k hr (labelCasimir r)).const_mul (2 / (f : ℝ))
  have hl : Integrable (logSecond M h r) (recordPrior M r) := by
    apply hi.mono' (logSecondMeasurable M h r).aestronglyMeasurable
    filter_upwards [hu] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (logSecondNonneg M h k z)]
    exact hz
  have he := integral_mono_ae hl hi hu
  rw [integral_const_mul,recordCasimir M h k hr] at he
  exact ⟨hl,he⟩

/-- v2 下界附录的后验二阶矩预算。原始 POVM 的结果空间可任意选取。 -/
theorem posteriorBudget (hr : 0 < r) (hk : 2*r ≤ f) :
    letI : NeZero (2*f) := ⟨by omega⟩
    (∫ z, Real.log (∫ P, projectedDensity M f r z P ^ 2
        ∂planeHaar (show f ≤ 2*f by omega)) ∂recordPrior M r) ≤
      2 / (f : ℝ) * ((n : ℝ)*r + n*((n : ℝ)-1)/r) := by
  let : NeZero (2*f) := ⟨by omega⟩
  exact (posteriorBudgetAux M (by omega) hr hk).2

end
end TrimmedKeyl487
