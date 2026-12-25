import Papers.TrimmedKeyl487.DecoyDraw

open QIT Matrix MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] [MeasurableSpace I] [Nonempty I]
    {m f r d : ℕ} [NeZero m] [NeZero f] {ε : ℝ}

def hermTrial (I : Type) (m f : ℕ) (ε : ℝ) : Set (Trial I m f) :=
  {j | (drawY ε j.2.2).IsHermitian ∧ ∀ l, (j.2.1 l).IsHermitian}

omit [NeZero m] [NeZero f] [Nonempty I] in
theorem hermTrialMeas (ε : ℝ) : MeasurableSet (hermTrial I m f ε) := by
  have hh : MeasurableSet {A : CMatrix (Fin m) | A.IsHermitian} :=
    (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).measurableSet
  change MeasurableSet ({j : Trial I m f | (drawY ε j.2.2).IsHermitian} ∩
    {j | ∀ l, (j.2.1 l).IsHermitian})
  refine ((drawYMeasurable ε).comp measurable_snd.snd hh).inter ?_
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun l => ?_
  exact (show Measurable (fun j : Trial I m f => j.2.1 l) from
    (measurable_pi_apply l).comp measurable_snd.fst) hh

omit [NeZero m] in
theorem hermTrialAE (he : 0 < ε) (hs : ε ≤ 1/1024) :
    ∀ᵐ j ∂trialLaw I m f, j ∈ hermTrial I m f ε := by
  have hh : MeasurePreserving (drawY ε) (drawLaw m f) (gueLaw m) :=
    ⟨drawYMeasurable ε,drawYLaw m f he hs⟩
  have ha : ∀ᵐ j ∂trialLaw I m f, (drawY ε j.2.2).IsHermitian :=
    (hh.comp trialDraw).quasiMeasurePreserving.ae (gueHermitianAE m)
  have hb : ∀ᵐ j ∂trialLaw I m f, ∀ l, (j.2.1 l).IsHermitian := by
    apply ae_all_iff.mpr
    intro l
    exact (measurePreserving_fst.comp (decoyDraw (m := m) (f := f) l)).quasiMeasurePreserving.ae
      (gueHermitianAE m)
  exact ha.and hb

omit [NeZero m] [NeZero f] [Fintype I] [MeasurableSpace I] [Nonempty I] in
theorem hermTrialAssigned [DecidableEq I] {j : Trial I m f} (hj : j ∈ hermTrial I m f ε)
    (l : I) : (assignedList ε j l).IsHermitian := by
  by_cases h : l = j.1
  · rw [h,assignedList,update_self]
    exact hj.1
  · rw [assignedList,update_of_ne h]
    exact hj.2 l

variable (k : r ≤ f) (t : f < m) (h : m ≤ d)

def badDecoys (I : Type) (ε : ℝ) := ⋃ l : I, largeDecoy k t h ε l

theorem badDecoysMeas (ε : ℝ) : MeasurableSet (badDecoys k t h I ε) :=
  MeasurableSet.iUnion (largeDecoyMeas k t h ε)

theorem badDecoysTail (hr : 0 < r) (he : 0 ≤ ε) :
    (trialLaw I m f).real (badDecoys k t h I ε) ≤
      2 * Fintype.card I * Real.exp (-(16:ℝ)^2 * m * r * ε^2 / 2) := by
  refine (measureReal_iUnion_fintype_le (largeDecoy k t h ε)).trans ?_
  refine (Finset.sum_le_sum fun i _ => largeDecoyTail k t h hr he i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end
end TrimmedKeyl487
