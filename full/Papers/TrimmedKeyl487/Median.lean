import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section

variable {b a : ℕ}

abbrev Major (b : ℕ) := {s : Finset (Fin b) // b < 2*s.card}

theorem majorInter (s t : Major b) : ∃ i ∈ s.val, i ∈ t.val := by
  have h := Finset.card_union_add_card_inter s.val t.val
  have hu := (s.val ∪ t.val).card_le_univ
  rw [Fintype.card_fin] at hu
  obtain ⟨i,hi⟩ := Finset.card_pos.mp
    (show 0 < (s.val ∩ t.val).card by omega)
  exact ⟨i,Finset.mem_inter.mp hi⟩

def medianValue (v : Fin b → ℝ) := ⨅ s : Major b, ⨆ i : s.val, v i.val

theorem medianMeasurable : Measurable (medianValue (b := b)) := by
  unfold medianValue
  exact Measurable.iInf fun s => Measurable.iSup fun i =>
    measurable_pi_apply i.val

theorem medianBounds {v : Fin b → ℝ} {l u : ℝ}
    (s : Major b) (h : ∀ i ∈ s.val, l ≤ v i ∧ v i ≤ u) :
    l ≤ medianValue v ∧ medianValue v ≤ u := by
  let : Nonempty (Major b) := ⟨s⟩
  obtain ⟨i,hi,_⟩ := majorInter s s
  let : Nonempty s.val := ⟨⟨i,hi⟩⟩
  constructor
  · refine le_ciInf fun t => ?_
    obtain ⟨j,hj,hjt⟩ := majorInter s t
    exact le_ciSup_of_le (finite_range _).bddAbove ⟨j,hjt⟩ (h j hj).1
  · refine ciInf_le_of_le (finite_range _).bddBelow s ?_
    exact ciSup_le fun j => (h j.val j.property).2

def coordinateMedian (x : Fin b → Fin a → ℝ) : Fin a → ℝ :=
  fun i => medianValue (fun j => x j i)

theorem coordinateMedianMeas : Measurable (coordinateMedian (a := a) (b := b)) :=
  by
    apply Measurable.of_eval
    intro i
    apply medianMeasurable.comp (f := fun x : Fin b → Fin a → ℝ => fun j => x j i)
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply i).comp (measurable_pi_apply j)

theorem medianAccuracy {x : Fin b → Fin a → ℝ} {v : Fin a → ℝ} {ε : ℝ}
    (s : Major b) (h : ∀ j ∈ s.val, ∀ i, |x j i - v i| ≤ ε) :
    ∀ i, |coordinateMedian x i - v i| ≤ ε := by
  intro i
  have ht (j : Fin b) (hj : j ∈ s.val) :
      v i - ε ≤ x j i ∧ x j i ≤ v i + ε := by
    obtain ⟨hl,hu⟩ := abs_le.mp (h j hj i)
    constructor <;> linarith
  obtain ⟨hl,hu⟩ := medianBounds (v := fun j => x j i) s ht
  unfold coordinateMedian
  apply abs_le.mpr
  constructor <;> linarith

end
end TrimmedKeyl487
