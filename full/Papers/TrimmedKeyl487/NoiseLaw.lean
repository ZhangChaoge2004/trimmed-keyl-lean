import Papers.TrimmedKeyl487.NormalTail
import Papers.TrimmedKeyl487.SignalMass

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder NNReal Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {m f r d : ℕ}

def noiseVariance (m r : ℕ) : ℝ≥0 := (1 / ((m:ℝ)*r)).toNNReal

theorem noiseVarianceVal (m r : ℕ) : (noiseVariance m r : ℝ) = 1 / ((m:ℝ)*r) :=
  Real.coe_toNNReal _ (by positivity)

theorem noiseVariancePositive (hm : 0 < m) (hr : 0 < r) : 0 < noiseVariance m r :=
  Real.toNNReal_pos.mpr (by positivity)

theorem noiseLaw {ρ : CMatrix (Fin m)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hh : ρ^2 = (r:ℝ)⁻¹ • ρ) :
    (gueLaw m).map (fun Z => (ρ*Z).trace.re) = gaussianReal 0 (noiseVariance m r) := by
  rw [gueFunctionalLaw ρ hp.1,← sq,hh,trace_smul,ht,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.one_re,mul_one,noiseVariance]
  simp only [div_eq_mul_inv,one_mul,_root_.mul_inv_rev]

theorem scalarReadMeasurable (ρ : CMatrix (Fin m)) :
    Measurable (fun Z => (ρ*Z).trace.re) :=
  (Complex.continuous_re.comp (continuous_const.matrix_mul continuous_id).matrix_trace).measurable

theorem noiseSign (hm : 0 < m) (hr : 0 < r) {ρ : CMatrix (Fin m)}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hh : ρ^2 = (r:ℝ)⁻¹ • ρ) :
    (gueLaw m).real {Z | 0 ≤ (ρ*Z).trace.re} = 1/2 := by
  have hs := map_measureReal_apply (μ := gueLaw m) (scalarReadMeasurable ρ)
    (measurableSet_Ici (a := (0:ℝ)))
  rw [noiseLaw hp ht hh,normalSign (noiseVariancePositive hm hr)] at hs
  exact hs.symm

theorem fixedNoiseTail (hm : 0 < m) (hr : 0 < r) {ρ : CMatrix (Fin m)}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hh : ρ^2 = (r:ℝ)⁻¹ • ρ)
    {a : ℝ} (ha : 0 ≤ a) :
    (gueLaw m).real {Z | a ≤ |(ρ*Z).trace.re|} ≤ 2 * Real.exp (-a^2 * m * r / 2) := by
  have hu := normalReadTail (scalarReadMeasurable ρ) (noiseLaw hp ht hh) ha
  rw [noiseVarianceVal] at hu
  have he : -a^2 / (2 * (1 / ((m:ℝ)*r))) = -a^2 * m * r / 2 := by
    field_simp
  rw [he] at hu
  exact hu

theorem clippedNoiseTail (h : m ≤ d) (hm : 0 < m) (hr : 0 < r)
    {ρ : CMatrix (Fin m)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hh : ρ^2 = (r:ℝ)⁻¹ • ρ)
    {ε : ℝ} (he : 0 ≤ ε) :
    (gueLaw m).real {Z | ε < |(zeroPad h ρ * plantedQuery h Z).trace.re|} ≤
      2 * Real.exp (-(16:ℝ)^2 * m * r * ε^2 / 2) := by
  have hs : {Z | ε < |(zeroPad h ρ * plantedQuery h Z).trace.re|} ⊆
      {Z | 16*ε ≤ |(ρ*Z).trace.re|} := by
    intro Z hZ
    simp only [mem_ofPred_eq,plantedRead,abs_div] at hZ
    have hz := clipScalePositive Z
    unfold clipScale at hz
    rw [abs_of_pos hz,lt_div_iff₀ hz] at hZ
    exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) he).trans hZ.le)
  refine (measureReal_mono hs).trans ((fixedNoiseTail hm hr hp ht hh
    (show 0 ≤ 16*ε by positivity)).trans_eq ?_)
  congr 2
  ring

theorem independentPlantedTail [NeZero m] (h : m ≤ d) (k : r ≤ f) (t : f < m)
    (hr : 0 < r) (p : CMatrix (Fin m) × Rotation f) {ε : ℝ} (he : 0 ≤ ε) :
    (gueLaw m).real {Z | ε < |(zeroPad h (plantedState k t p) * plantedQuery h Z).trace.re|} ≤
      2 * Real.exp (-(16:ℝ)^2 * m * r * ε^2 / 2) := by
  obtain ⟨hp,ht,hh⟩ := plantedStateProperties k t hr p
  exact clippedNoiseTail h (NeZero.pos m) hr hp ht hh he

end
end TrimmedKeyl487
