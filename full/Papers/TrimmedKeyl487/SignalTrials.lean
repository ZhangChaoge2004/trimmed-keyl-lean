import Papers.TrimmedKeyl487.HermTrial

open QIT Matrix MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] [MeasurableSpace I] [Nonempty I]
    {f r d : ℕ} [NeZero f] {ε : ℝ} (k : r ≤ f)

section
variable {m : ℕ} [NeZero m] (t : f < m) (h : m ≤ d)

def excludedSamples (I : Type) (ε : ℝ) :=
  badDecoys k t h I ε ∪ (hermTrial I m f ε)ᶜ

def signalTrials (I : Type) (ε : ℝ) : Set (Trial I m f) :=
  {j | 4*ε < drawnRead k t h ε j.2.2} \ excludedSamples k t h I ε

theorem excludedMeas (ε : ℝ) : MeasurableSet (excludedSamples k t h I ε) :=
  (badDecoysMeas k t h ε).union (hermTrialMeas ε).compl

theorem signalTrialsMeas (ε : ℝ) : MeasurableSet (signalTrials k t h I ε) :=
  (measurableSet_lt measurable_const ((drawnReadMeasurable k t h ε).comp
    (trialDraw (I := I) (m := m) (f := f)).measurable)).diff (excludedMeas k t h ε)

theorem excludedMass (hr : 0 < r) (he : 0 < ε) (hs : ε ≤ 1/1024) :
    (trialLaw I m f).real (excludedSamples k t h I ε) ≤
      2 * Fintype.card I * Real.exp (-(16:ℝ)^2 * m * r * ε^2 / 2) := by
  have heq : excludedSamples k t h I ε =ᵐ[trialLaw I m f] badDecoys k t h I ε := by
    filter_upwards [hermTrialAE he hs] with j hj
    exact propext (by simp [excludedSamples,hj])
  rw [measureReal_congr heq]
  exact badDecoysTail k t h hr he.le

end

theorem signalTrialsMass (hr : 0 < r) (h' : 2*f ≤ d) (he : 0 < ε) (hs : ε ≤ 1/1024) :
    letI : NeZero (2*f) := ⟨by omega⟩
    let t' : f < 2*f := by omega
    3/256 - 2 * Fintype.card I * Real.exp (-(16:ℝ)^2 * (2*f:ℕ) * r * ε^2 / 2) <
      (trialLaw I (2*f) f).real (signalTrials k t' h' I ε) := by
  let : NeZero (2*f) := ⟨by omega⟩
  have t' : f < 2*f := by omega
  have hh : MeasurableSet {q | 4*ε < drawnRead k t' h' ε q} :=
    measurableSet_lt measurable_const (drawnReadMeasurable k t' h' ε)
  have ha := preserveReal (trialDraw (I := I)) hh
  have hx : 3/256 < (trialLaw I (2*f) f).real
      {j | 4*ε < drawnRead k t' h' ε j.2.2} :=
    (strictSignalMass k hr h' he hs).trans_eq ha.symm
  refine lt_of_lt_of_le ?_ le_measureReal_sdiff
  exact (sub_lt_sub_right hx _).trans_le
    (sub_le_sub_left (excludedMass (I := I) k t' h' hr he hs) _)

end
end TrimmedKeyl487
