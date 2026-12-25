import Papers.TrimmedKeyl487.Centered
import Mathlib.Analysis.Complex.ExponentialBounds

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n M r : ℕ} {ε δ F : ℝ}

theorem cutoffFactor (d : ℕ) (hn : 0 < n) : (cutoff d n : ℝ) ≤ 12 * Real.sqrt n := by
  have hs : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hn
  have he : 4 * Real.exp 1 ≤ 11 := by linarith [Real.exp_one_lt_d9]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.exp 1 * Real.sqrt n by positivity)
  apply (Nat.cast_le.mpr (min_le_right d ⌈4 * Real.exp 1 * Real.sqrt n⌉₊)).trans
  linarith [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg n)]

def shapeSum (ρ : CMatrix (Fin d)) (n v : ℕ) : ℝ :=
  ∑ a : Diagram d n with v ≤ discarded (heights a) (cutoff d n), (physicalWeight a ρ).re

variable [NeZero d] {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef)

theorem rawTail (n v : ℕ) :
    (rawLaw hp n).real {z | v ≤ jCount z} = shapeSum ρ n v := by
  let s : Set (Outcome d n) := {z | v ≤ jCount z}
  let g := s.indicator (fun _ => (1 : ℝ))
  have hm : MeasurableSet s := measurableSet_le measurable_const countMeasurable
  have hg (a : Diagram d n) (U : FlagUnitary d) : g (a,U) =
      if v ≤ discarded (heights a) (cutoff d n) then 1 else 0 := by
    simp [g,s,Set.indicator,jCount]
  have hc (a : Diagram d n) : Continuous (fun U => g (a,U)) := by
    simp_rw [hg]
    exact continuous_const
  have hh := (TKBounds.cartanJointIntegral (fun a : Diagram d n => diagramBlock hp a)
    (cutoff d n) g hc).2
  rw [← integral_indicator_one hm]
  refine hh.trans ?_
  rw [shapeSum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [hg,diagramDensity]
  split
  · simp only [one_mul,trimMass,jointProbability]
  · simp

theorem liftMoment (hn : 0 < n) (ht : ρ.trace = 1) (hr : ρ.rank ≤ r)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (hz : A.trace = 0)
    (hF : (A*A).trace.re ≤ F) (ε : ℝ) :
    TKBounds.TruncMoment (rawLaw hp n) {z | (jCount z : ℝ) ≤ n*ε/8}
      (TKBounds.queryError decoder ρ A) n (ε/2) ((min (cutoff d n) r : ℕ) * F) := by
  have hm := rawMoment hp hr hn ht ha hb hz (ε/2)
  rw [show (n : ℝ)*(ε/2)/4 = n*ε/8 by ring] at hm
  intro t ht ht1
  obtain ⟨hi,he⟩ := hm t ht ht1
  refine ⟨hi,he.trans (Real.exp_le_exp.mpr ?_)⟩
  gcongr

theorem signedMoment (hn : 0 < n) (ht : ρ.trace = 1) (hr : ρ.rank ≤ r)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (hF : 0 ≤ F)
    (hf : ((centered A)ᴴ * centered A).trace.re ≤ F) (ε : ℝ) (s : Bool) :
    TKBounds.TruncMoment (rawLaw hp n) {z | (jCount z : ℝ) ≤ n*ε/8}
      (fun z => if s then TKBounds.queryError decoder ρ A z / 2 else -(TKBounds.queryError decoder ρ A z / 2))
      n (ε/2) ((min (cutoff d n) r : ℕ) * F) := by
  have he : (halfQuery A * halfQuery A).trace.re ≤ F := by rw [halfFrobenius ha];linarith
  have heq : TKBounds.queryError decoder ρ (halfQuery A) =
      (fun z : Outcome d n => TKBounds.queryError decoder ρ A z / 2) := funext (halfError ht hn A)
  cases s
  · have hneg : TKBounds.queryError decoder ρ (-halfQuery A) =
        (fun z : Outcome d n => -(TKBounds.queryError decoder ρ A z / 2)) := by
      funext z
      rw [← halfError ht hn A z,TKBounds.queryError,TKBounds.queryError]
      simp [sub_eq_add_neg,add_comm]
    simp only [Bool.false_eq_true,ite_false,← hneg]
    exact liftMoment hp hn ht hr (halfStar ha).neg (by rw [norm_neg];exact halfBound ha hb)
      (by rw [trace_neg,halfTrace,neg_zero]) (by simpa using he) ε
  · simp only [ite_true,← heq]
    exact liftMoment hp hn ht hr (halfStar ha) (halfBound ha hb) (halfTrace _) he ε

def badList (ρ : CMatrix (Fin d)) (A : Fin M → CMatrix (Fin d)) (ε : ℝ) : Set (Outcome d n) :=
  {z | ∃ i, ε < |TKBounds.queryError decoder ρ (A i) z|}

/-- 仅保留丢弃格数的尾界。其余概率与矩条件均由真实输入推出。 -/
theorem rawAccuracyOfTail (hn : 0 < n) (hm : 1 ≤ M) (ht : ρ.trace = 1) (hr : ρ.rank ≤ r)
    (A : Fin M → CMatrix (Fin d)) (ha : ∀ i, (A i).IsHermitian) (hb : ∀ i, ‖A i‖ ≤ 1)
    (hf : ∀ i, ((centered (A i))ᴴ * centered (A i)).trace.re ≤ F)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hF : 0 ≤ F)
    (hshape : ∀ v : ℕ, 1 ≤ v → shapeSum ρ n v ≤ Real.exp (-Real.log 8*v))
    (hbudget : 256 * TKBounds.rate r F (Real.log (2*M/δ)) ε ≤ n) :
    (rawLaw hp n).real (badList ρ A ε) ≤ δ := by
  let := rawProbability hp n ht
  apply TKBounds.upperFromTruncatedMGF (fun _ => rawLaw hp n) decoder jCount ρ A
    (r:=r) (q:=((min (cutoff d n) r : ℕ) : ℝ)) hn hm hε hε1 hδ hδ1 hF (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (min_le_right _ _)) ((Nat.cast_le.mpr (min_le_left _ _)).trans (cutoffFactor d hn))
      _ _ hbudget
  · intro v hv
    rw [rawTail]
    exact hshape v hv
  · intro i s
    exact signedMoment hp hn ht hr (ha i) (hb i) hF (hf i) ε s

end
end TrimmedKeyl487
