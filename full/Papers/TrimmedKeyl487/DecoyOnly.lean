import Papers.TrimmedKeyl487.SignalTrials

open QIT Matrix MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] [MeasurableSpace I] [Nonempty I] [MeasurableSingletonClass I]
    {m f r d : ℕ} [NeZero m] [NeZero f] {ε : ℝ}
    (k : r ≤ f) (t : f < m) (h : m ≤ d)

def decoyOnly (I : Type) (ε : ℝ) : Set (Trial I m f) :=
  ⋃ l : I, {j | j.1 ≠ l} ∩ largeDecoy k t h ε l

theorem decoyOnlyMeas (ε : ℝ) : MeasurableSet (decoyOnly k t h I ε) :=
  MeasurableSet.iUnion fun l => (measurable_fst (measurableSet_singleton l).compl).inter
    (largeDecoyMeas k t h ε l)

theorem decoyExclusion (ε : ℝ) (l : I) :
    (trialLaw I m f).real ({j | j.1 ≠ l} ∩ largeDecoy k t h ε l) =
      (1-1/(Fintype.card I : ℝ)) * (trialLaw I m f).real (largeDecoy k t h ε l) := by
  let B : Set ((I → CMatrix (Fin m)) × Draw m f) :=
    {p | ε < |trialValue k t h p.2 (p.1 l)|}
  have he : largeDecoy k t h ε l = univ ×ˢ B := by
    ext p
    simp [largeDecoy,B]
  have hs : {j : Trial I m f | j.1 ≠ l} ∩ largeDecoy k t h ε l = {l}ᶜ ×ˢ B := by
    ext p
    simp [he]
  have hv : (uniformOn univ).real ({l}ᶜ : Set I) = 1-1/(Fintype.card I : ℝ) := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _),measureReal_def,uniformOn_univ,
      Measure.count_singleton,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_natCast]
  rw [hs,he,trialLaw,measureReal_prod_prod,measureReal_prod_prod,hv,probReal_univ,one_mul]

theorem decoyOnlyTail (hr : 0 < r) (he : 0 ≤ ε) :
    (trialLaw I m f).real (decoyOnly k t h I ε) ≤
      2 * (Fintype.card I - (1:ℝ)) * Real.exp (-(16:ℝ)^2 * m * r * ε^2 / 2) := by
  have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hp : 0 < (Fintype.card I : ℝ) := by linarith
  have hw : 0 ≤ 1-1/(Fintype.card I : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  unfold decoyOnly
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simp_rw [decoyExclusion k t h ε]
  refine (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (largeDecoyTail k t h hr he i) hw).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

end
end TrimmedKeyl487
