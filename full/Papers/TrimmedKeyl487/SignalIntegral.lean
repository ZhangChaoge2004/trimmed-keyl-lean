import Papers.TrimmedKeyl487.ReadVariance
import Papers.TrimmedKeyl487.CrossTrace

open QIT Matrix MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {m f r : ℕ} [NeZero m] [NeZero f] (k : r ≤ f) (t : f < m)

def signalLaw (m f : ℕ) [NeZero f] := (gueLaw m).prod (rotations f)

instance signalProb : IsProbabilityMeasure (signalLaw m f) := by
  unfold signalLaw
  infer_instance

theorem jointGueHermitian (m f : ℕ) [NeZero f] :
    ∀ᵐ p ∂signalLaw m f, p.1.IsHermitian :=
  Measure.quasiMeasurePreserving_fst.ae (gueHermitianAE m)

theorem squareReadIntegrable (hr : 0 < r) : Integrable (squareRead k t) (signalLaw m f) := by
  have hu := ((gueTraceSquare (Nat.zero_lt_of_lt t)).1.div_const (r:ℝ)).comp_fst (rotations f)
  apply hu.mono' (squareReadMeasurable k t).aestronglyMeasurable
  filter_upwards [jointGueHermitian m f] with p hp
  obtain ⟨hl,hh⟩ := readBounds k t hr p hp
  rw [Real.norm_eq_abs,abs_of_nonneg ((sq_nonneg _).trans hl)]
  exact hh

theorem signalSqIntegrable (hr : 0 < r) :
    Integrable (fun p => signal k t p ^ 2) (signalLaw m f) := by
  apply (squareReadIntegrable k t hr).mono' ((signalMeasurable k t).pow_const 2).aestronglyMeasurable
  filter_upwards [jointGueHermitian m f] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (readBounds k t hr p hp).1

theorem signalIntegrable (hr : 0 < r) : Integrable (signal k t) (signalLaw m f) :=
  ((memLp_two_iff_integrable_sq (signalMeasurable k t).aestronglyMeasurable).mpr
    (signalSqIntegrable k t hr)).integrable (by norm_num)

theorem squareReadMarginal (hr : 0 < r) :
    Integrable (fun X => (topPlane t X * (X*X)).trace.re / f) (gueLaw m) ∧
    (∫ p, squareRead k t p ∂signalLaw m f) =
      ∫ X, (topPlane t X * (X*X)).trace.re / f ∂gueLaw m := by
  have hi := squareReadIntegrable k t hr
  unfold signalLaw squareRead at hi ⊢
  have ha := hi.integral_prod_left
  simp only [stateReadMean k t hr] at ha
  refine ⟨ha,?_⟩
  rw [integral_prod _ hi]
  simp only [stateReadMean k t hr]

theorem signalMarginal (hr : 0 < r) :
    Integrable (fun X => (topPlane t X * X).trace.re / f) (gueLaw m) ∧
    (∫ p, signal k t p ∂signalLaw m f) =
      ∫ X, (topPlane t X * X).trace.re / f ∂gueLaw m := by
  have hi := signalIntegrable k t hr
  unfold signalLaw signal at hi ⊢
  have ha := hi.integral_prod_left
  simp only [stateReadMean k t hr] at ha
  refine ⟨ha,?_⟩
  rw [integral_prod _ hi]
  simp only [stateReadMean k t hr]

theorem signalSquareBound (hr : 0 < r) :
    (∫ p, signal k t p ^ 2 ∂signalLaw m f) ≤ (m:ℝ) / f := by
  have h := integral_mono_ae (signalSqIntegrable k t hr) (squareReadIntegrable k t hr)
    ((jointGueHermitian m f).mono fun p hp => (readBounds k t hr p hp).1)
  obtain ⟨hi,he⟩ := squareReadMarginal k t hr
  obtain ⟨hj,ht⟩ := gueTraceSquare (Nat.zero_lt_of_lt t)
  rw [he] at h
  have hh := integral_mono_ae hi (hj.div_const (f:ℝ)) ((gueHermitianAE m).mono fun X hx =>
    div_le_div_of_nonneg_right (projectedSquare (topIsPlane t X) hx).2 (Nat.cast_nonneg f))
  rw [integral_div (f:ℝ) (fun X : CMatrix (Fin m) => (X*X).trace.re),ht] at hh
  exact h.trans hh

end
end TrimmedKeyl487
