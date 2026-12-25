import Papers.TrimmedKeyl487.DrawQuery

open QIT Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {m f r d : ℕ} {ε : ℝ}

theorem traceProductReal {A B : CMatrix (Fin m)} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*B).trace.re : ℂ) = (A*B).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (A*B).trace = _
  rw [← trace_conjTranspose,conjTranspose_mul,ha.eq,hb.eq,trace_mul_comm]

theorem realPlantedRead (h : m ≤ d) {ρ Y : CMatrix (Fin m)} (hp : ρ.IsHermitian)
    (hy : Y.IsHermitian) :
    ((zeroPad h ρ * plantedQuery h Y).trace.re : ℂ) = (zeroPad h ρ * plantedQuery h Y).trace :=
  traceProductReal (zeroPadStar h hp) (zeroPadStar h (clipHermitian hy))

theorem strictSignalMass (k : r ≤ f) (hr : 0 < r) (h : 2*f ≤ d)
    (he : 0 < ε) (hs : ε ≤ 1/1024) :
    letI : NeZero f := ⟨by omega⟩
    letI : NeZero (2*f) := ⟨by omega⟩
    let t : f < 2*f := by omega
    3/256 < ((signalLaw (2*f) f).prod (gueLaw (2*f))).real
      {q | 4*ε < drawnRead k t h ε q} := by
  let : NeZero f := ⟨by omega⟩
  let : NeZero (2*f) := ⟨by omega⟩
  have t : f < 2*f := by omega
  let μ := (signalLaw (2*f) f).prod (gueLaw (2*f))
  let B := {q : Draw (2*f) f | 16 < ‖drawY ε q‖}
  have hl : μ.real B < 1/256 := drawYLoss (2*f) f (by omega) he hs
  have hg : 1/64 ≤ μ.real (strictGood k t) := by
    rw [show μ.real (strictGood k t) = μ.real (goodNoise k t) from strictGoodMass k t hr]
    exact goodNoiseLower k hr
  have hi : strictGood k t \ B ⊆ {q | 4*ε < drawnRead k t h ε q} :=
    fun _ hq => drawnReadStrict k t h he hs hq.1 (not_lt.mp hq.2)
  have hd : μ.real (strictGood k t) - μ.real B ≤ μ.real (strictGood k t \ B) :=
    le_measureReal_sdiff
  exact (show 3/256 < μ.real (strictGood k t \ B) by linarith).trans_le (measureReal_mono hi)

theorem gueSignalSeparation (k : r ≤ f) (hr : 0 < r) (h : 2*f ≤ d)
    (he : 0 < ε) (hs : ε ≤ 1/1024) :
    letI : NeZero f := ⟨by omega⟩
    letI : NeZero (2*f) := ⟨by omega⟩
    let t : f < 2*f := by omega
    3/256 ≤ ((signalLaw (2*f) f).prod (gueLaw (2*f))).real
      {q | 4*ε ≤ drawnRead k t h ε q} ∧
    ∀ p, (gueLaw (2*f)).real
      {Z | ε < |(zeroPad h (plantedState k t p) * plantedQuery h Z).trace.re|} ≤
      2 * Real.exp (-(16:ℝ)^2 * (2*f:ℕ) * r * ε^2 / 2) := by
  let : NeZero f := ⟨by omega⟩
  let : NeZero (2*f) := ⟨by omega⟩
  have t : f < 2*f := by omega
  refine ⟨?_,fun p => independentPlantedTail h k t hr p he.le⟩
  have hi : {q | 4*ε < drawnRead k t h ε q} ⊆ {q | 4*ε ≤ drawnRead k t h ε q} := by
    intro q hq
    exact (show 4*ε < drawnRead k t h ε q from hq).le
  exact (strictSignalMass k hr h he hs).le.trans (measureReal_mono hi)

theorem strictSignalEstimate {a z : ℝ} (hs : 4*ε < z) (he : |a-z| ≤ ε) :
    3*ε < a := by linarith [(abs_le.mp he).1]

end
end TrimmedKeyl487
