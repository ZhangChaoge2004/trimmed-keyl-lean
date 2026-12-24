import Papers.TrimmedKeyl487.Accuracy

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n M r : ℕ} {ε δ F : ℝ} [NeZero d] {ρ : CMatrix (Fin d)}

def recordLaw (hp : ρ.PosSemidef) (n : ℕ) := (rawLaw hp n).map fixEmpty

theorem recordProbability (hp : ρ.PosSemidef) (n : ℕ) (ht : ρ.trace = 1) :
    IsProbabilityMeasure (recordLaw hp n) := by
  let := rawProbability hp n ht
  constructor
  rw [recordLaw,Measure.map_apply fixMeasurable MeasurableSet.univ,Set.preimage_univ,measure_univ]

omit [NeZero d] in
theorem badListMeasurable (ρ : CMatrix (Fin d)) (A : Fin M → CMatrix (Fin d)) (ε : ℝ) :
    MeasurableSet (badList (n:=n) ρ A ε) := by
  unfold badList
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  have hc : Continuous (fun B : CMatrix (Fin d) => (B * A i).trace.re) := by
    unfold Matrix.trace
    fun_prop
  have he : Measurable (fun z : Outcome d n => (decoder z * A i).trace.re - (ρ * A i).trace.re) :=
    (hc.measurable.comp decoderMeasurable).sub_const _
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp he)

omit [NeZero d] in
theorem traceRealPair {R A : CMatrix (Fin d)} (hr : R.IsHermitian) (ha : A.IsHermitian) :
    ((R*A).trace.re : ℂ) = (R*A).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star _ = _
  rw [← trace_conjTranspose,conjTranspose_mul,hr.eq,ha.eq,trace_mul_comm]

def simultaneous (ρ : CMatrix (Fin d)) (A : Fin M → CMatrix (Fin d)) (ε : ℝ) : Set (Outcome d n) :=
  {z | ∀ i, ‖(decoder z * A i).trace - (ρ * A i).trace‖ ≤ ε}

theorem simultaneousCompl (hp : ρ.PosSemidef) (hn : 0 < n) (A : Fin M → CMatrix (Fin d))
    (ha : ∀ i, (A i).IsHermitian) (ε : ℝ) :
    simultaneous (n:=n) ρ A ε = (badList ρ A ε)ᶜ := by
  ext z
  have he (i : Fin M) :
      ‖(decoder z * A i).trace - (ρ * A i).trace‖ = |TKBounds.queryError decoder ρ (A i) z| := by
    have heq : (TKBounds.queryError decoder ρ (A i) z : ℂ) =
        (decoder z * A i).trace - (ρ * A i).trace := by
      rw [TKBounds.queryError,Complex.ofReal_sub,
        traceRealPair (decoderProperties hn (Nat.pos_of_ne_zero (NeZero.ne _)) z).1 (ha i),
        traceRealPair hp.isHermitian (ha i)]
    rw [← heq,Complex.norm_real,Real.norm_eq_abs]
  simp [simultaneous,badList,he]

/-- 条件终点，保留唯一未接通的形状尾界。 -/
theorem accuracyOfTail (hp : ρ.PosSemidef) (hn : 0 < n) (hm : 1 ≤ M) (ht : ρ.trace = 1)
    (hr : ρ.rank ≤ r) (A : Fin M → CMatrix (Fin d))
    (ha : ∀ i, (A i).IsHermitian) (hb : ∀ i, ‖A i‖ ≤ 1)
    (hf : ∀ i, ((centered (A i))ᴴ * centered (A i)).trace.re ≤ F)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hF : 0 ≤ F)
    (hshape : ∀ v : ℕ, 1 ≤ v → shapeSum ρ n v ≤ Real.exp (-Real.log 8*v))
    (hbudget : 256 * TKBounds.rate r F (Real.log (2*M/δ)) ε ≤ n) :
    1-δ ≤ (recordLaw hp n).real (simultaneous ρ A ε) := by
  let := recordProbability hp n ht
  rw [simultaneousCompl hp hn A ha,probReal_compl_eq_one_sub (badListMeasurable _ _ _)]
  apply sub_le_sub_left
  rw [recordLaw,map_measureReal_apply fixMeasurable (badListMeasurable _ _ _)]
  have hs : fixEmpty ⁻¹' badList (n:=n) ρ A ε = badList ρ A ε := by
    ext z
    simp [badList,TKBounds.queryError,fixDecoder]
  rw [hs]
  exact rawAccuracyOfTail hp hn hm ht hr A ha hb hf hε hε1 hδ hδ1 hF hshape hbudget

end
end TrimmedKeyl487
