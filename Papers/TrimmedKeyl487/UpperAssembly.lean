import Papers.TrimmedKeyl487.UpperMixture
import Papers.TrimmedKeyl487.Refinement

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

scoped instance flagMeas {m : ℕ} : MeasurableSpace (FlagUnitary m) := borel _
scoped instance flagBorel {m : ℕ} : BorelSpace (FlagUnitary m) := ⟨rfl⟩
scoped instance flagCompact {m : ℕ} [NeZero m] : CompactSpace (FlagUnitary m) :=
  TKBounds.flagUnitaryCompact m
scoped instance flagProbability {m : ℕ} [NeZero m] : IsProbabilityMeasure (TKBounds.flagHaar m) :=
  TKBounds.flagHaarProbability m

abbrev Outcome (d n : ℕ) := Diagram d n × FlagUnitary d

def jCount (z : Outcome d n) := discarded (heights z.1) (cutoff d n)

def decoder (z : Outcome d n) := reportMatrix (heights z.1) (cutoff d n) n z.2

def fixEmpty (z : Outcome d n) : Outcome d n :=
  (z.1,recordedFlag (heights z.1) (cutoff d n) z.2)

theorem fixCount (z : Outcome d n) : jCount (fixEmpty z) = jCount z := rfl

theorem fixDecoder (z : Outcome d n) : decoder (fixEmpty z) = decoder z :=
  recordedReport _ _ _ _

theorem decoderProperties (hn : 0 < n) (hd : 0 < d) (z : Outcome d n) :
    (decoder z).IsHermitian ∧ (decoder z).trace = 1 :=
  ⟨reportHermitian _ _ _ _,reportTrace _ _ _ (heightsSorted _) (heightsSum _) hd hn _⟩

theorem countMeasurable : Measurable (jCount (d:=d) (n:=n)) :=
  measurable_from_prod_countable_right fun a =>
    (show Measurable (fun _ : FlagUnitary d => discarded (heights a) (cutoff d n)) from measurable_const)

theorem decoderMeasurable : Measurable (decoder (d:=d) (n:=n)) :=
  measurable_from_prod_countable_right fun a =>
    (reportContinuous (heights a) (cutoff d n) n).measurable

theorem fixMeasurable : Measurable (fixEmpty (d:=d) (n:=n)) := by
  apply measurable_from_prod_countable_right
  intro a
  apply measurable_const.prodMk
  by_cases he : ∑ b, (shortCols (heights a) (cutoff d n) b).val = 0
  · simp only [recordedFlag,ite_eq_left he]
    exact measurable_const
  · simp only [recordedFlag,ite_eq_right he]
    exact measurable_id

theorem listJointMeasurable (M : ℕ) :
    Measurable (fun p : Outcome d n × (Fin M → CMatrix (Fin d)) =>
      fun i => (decoder p.1 * p.2 i).trace.re) := by
  apply Measurable.of_eval
  intro i
  have ha : Measurable (fun p : Outcome d n × (Fin M → CMatrix (Fin d)) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hm : Measurable (fun p : Outcome d n × (Fin M → CMatrix (Fin d)) =>
      decoder p.1 * p.2 i) := (decoderMeasurable.comp measurable_fst).mul ha
  have hc : Continuous (fun B : CMatrix (Fin d) => B.trace.re) := by
    unfold Matrix.trace
    fun_prop
  exact hc.measurable.comp hm

def diagramBlock {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (a : Diagram d n) :
    TKBounds.CartanBlock d where
  columns := n
  heights := heights a
  ordered := heightsSorted a
  state := inFlag (heights a) (blockState (jointBlocks d n) a ρ)
  positive := inFlagPositive _ (blockStatePSD (jointBlocks d n) a hp)

variable {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef)

theorem diagramSize (a : Diagram d n) : (diagramBlock hp a).boxes = n := heightsSum a

theorem diagramMass (a : Diagram d n) :
    (diagramBlock hp a).state.trace = physicalWeight a ρ :=
  (inFlagTrace _ _).trans (jointProbability a ρ)

theorem diagramSupport (a : Diagram d n) (j : TKBounds.FlagIndices (heights a)) :
    (diagramBlock hp a).state.col j ∈ TKBounds.flagCyclicSpace (heights a) := by
  rw [cyclicIsModel]
  let B := modelBasis (heights a)
  let X := blockState (jointBlocks d n) a ρ * Bᴴ
  have he : (diagramBlock hp a).state.col j = ∑ i, X i j • B.col i := by
    change (B * blockState (jointBlocks d n) a ρ * Bᴴ).col j = _
    rw [Matrix.mul_assoc]
    ext v
    simp [X,Matrix.mul_apply,Finset.sum_apply,Matrix.col,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (basisCol _ i)

theorem diagramRank {r : ℕ} (hr : ρ.rank ≤ r) (a : Diagram d n)
    (hs : (diagramBlock hp a).state ≠ 0) : (diagramBlock hp a).rows ≤ r := by
  apply (physicalShapeBound a ρ hr _).1
  rw [← diagramMass hp,Ne,(diagramBlock hp a).positive.trace_eq_zero_iff]
  exact hs

theorem diagramDensity (a : Diagram d n) (U : FlagUnitary d) :
    (diagramBlock hp a).weight (cutoff d n) U =
      trimDensity (heights a) (cutoff d n) (blockState (jointBlocks d n) a ρ) U :=
  (trimDensityFlag _ _ _ _).symm

variable [NeZero d]

theorem diagramExp (a : Diagram d n) {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    (diagramBlock hp a).fullTrace A t =
    (multiplicity a : ℝ) * (exp (t • blockGenerator (physicalBlocks d n) A a) * repAction a ρ).trace.re := by
  change (inFlag (heights a) (blockState (jointBlocks d n) a ρ) *
    exp (t • TKBounds.sectorGenerator (heights a) A)).trace.re = _
  have hg : repGenerator a A = modelGen (heights a) A :=
    modelGeneratorWires (heights a) (diagramOrder a) A
  rw [inFlagExp _ _ ha,physicalGenerator,hg,jointState,Matrix.smul_mul,trace_smul,
    nsmul_eq_mul,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,trace_mul_comm]

theorem diagramSum (n : ℕ) {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    (∑ a : Diagram d n, (diagramBlock hp a).fullTrace A t) = (ρ * exp (t • A)).trace.re ^ n := by
  simp_rw [diagramExp hp _ ha]
  exact physicalTraceExp n hp.isHermitian ha t

def rawLaw (n : ℕ) := TKBounds.cartanJointLaw (fun a : Diagram d n => diagramBlock hp a) (cutoff d n)

theorem rawProbability (n : ℕ) (ht : ρ.trace = 1) : IsProbabilityMeasure (rawLaw hp n) := by
  apply TKBounds.cartanJointProbability _ _ (diagramSupport hp)
  simp_rw [diagramMass hp]
  rw [← Complex.re_sum,physicalNormalization n ht,Complex.one_re]

theorem rawMoment {r : ℕ} (hr : ρ.rank ≤ r) (hn : 0 < n) (ht : ρ.trace = 1)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (hz : A.trace = 0) (x : ℝ) :
    TKBounds.TruncMoment (rawLaw hp n) {z | (jCount z : ℝ) ≤ n*x/4}
      (TKBounds.queryError decoder ρ A) n x ((min (cutoff d n) r : ℕ) * (A*A).trace.re) := by
  have he : TKBounds.queryError decoder ρ A = fun z : Outcome d n =>
      (diagramBlock hp z.1).readout (cutoff d n) A z.2/n - (ρ*A).trace.re := by
    funext z
    rw [TKBounds.queryError,decoder,reportTraceless _ _ _ _ ha hz]
    rfl
  rw [he]
  exact TKBounds.cartanTruncatedMoment (fun a : Diagram d n => diagramBlock hp a)
    n (cutoff d n) r hn (diagramSize hp) (diagramRank hp hr) ρ A hp ht ha hb
    (fun t _ _ => diagramSum hp n ha t) x

end
end TrimmedKeyl487
