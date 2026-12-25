import Papers.TrimmedKeyl487.StrictNoise
import Papers.TrimmedKeyl487.GUEBlend
import Papers.TrimmedKeyl487.OperatorTail

open QIT Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {m f r d : ℕ}

abbrev Draw (m f : ℕ) := (CMatrix (Fin m) × Rotation f) × CMatrix (Fin m)

def drawY (ε : ℝ) (q : Draw m f) : CMatrix (Fin m) :=
  mixInput (256*ε) (Real.sqrt (1-(256*ε)^2)) (q.1.1,q.2)

theorem drawYMeasurable (ε : ℝ) : Measurable (drawY (m := m) (f := f) ε) :=
  (mixContinuous (E := CMatrix (Fin m)) _ _).measurable.comp
    (measurable_fst.fst.prodMk measurable_snd)

theorem drawYLaw (m f : ℕ) [NeZero f] {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/1024) :
    ((signalLaw m f).prod (gueLaw m)).map (drawY ε) = gueLaw m := by
  have hp : ((signalLaw m f).prod (gueLaw m)).map (Prod.map Prod.fst id) =
      (gueLaw m).prod (gueLaw m) := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id,signalLaw,
      Measure.map_fst_prod,measure_univ,one_smul,Measure.map_id]
  have hm : Measurable (Prod.map (Prod.fst (α := CMatrix (Fin m)) (β := Rotation f))
      (id (α := CMatrix (Fin m)))) := measurable_fst.prodMap measurable_id
  have h := congrArg (Measure.map (mixInput (256*ε) (Real.sqrt (1-(256*ε)^2)))) hp
  rw [Measure.map_map (mixContinuous _ _).measurable hm,plantedMarginal m he hs] at h
  exact h

theorem drawYLoss (m f : ℕ) [NeZero f] (hm : 0 < m) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/1024) :
    ((signalLaw m f).prod (gueLaw m)).real {q | 16 < ‖drawY ε q‖} < 1/256 := by
  have hl := map_measureReal_apply (μ := (signalLaw m f).prod (gueLaw m)) (drawYMeasurable ε)
    (s := {A | 16 < ‖A‖}) (measurableSet_lt measurable_const measurable_id.norm)
  rw [drawYLaw m f he hs] at hl
  exact hl.symm.trans_lt (gueOpLoss hm)

section
variable [NeZero m] (k : r ≤ f) (t : f < m) (h : m ≤ d)

def drawnRead (ε : ℝ) (q : Draw m f) :=
  (zeroPad h (plantedState k t q.1) * plantedQuery h (drawY ε q)).trace.re

theorem drawnReadMeasurable (ε : ℝ) : Measurable (drawnRead k t h ε) :=
  (Complex.continuous_re.comp continuous_id.matrix_trace).measurable.comp
    (measurableCProduct ((zeroPadContinuous h).measurable.comp
      ((plantedStateMeasurable k t).comp measurable_fst))
      ((plantedContinuous h).measurable.comp (drawYMeasurable ε)))

theorem drawnReadStrict {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/1024)
    {q : Draw m f} (hq : q ∈ strictGood k t) (hy : ‖drawY ε q‖ ≤ 16) :
    4*ε < drawnRead k t h ε q := by
  have hx : 1/4 ≤ (plantedState k t q.1 * q.1.1).trace.re := hq.1
  have hz : 0 < (plantedState k t q.1 * q.2).trace.re := hq.2
  obtain ⟨ha,_,hb,_⟩ := plantedScale he hs
  rw [drawnRead,plantedRead,max_eq_left hy,drawY,mixInput,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,trace_add,trace_smul,trace_smul,Complex.real_smul,Complex.real_smul,
    Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  linarith [mul_pos hb hz,mul_le_mul_of_nonneg_left hx ha.le]

end
end
end TrimmedKeyl487
