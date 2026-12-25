import Mathlib.Probability.UniformOn
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} (ε : ℝ)

def crosses (I : Type) := {a : I → ℝ | ∃ i, 2*ε < a i}

def picks (i : I) := {a : I → ℝ | 2*ε < a i ∧ ∀ j, j ≠ i → a j ≤ 2*ε}

theorem crossesMeas (I : Type) [Fintype I] : MeasurableSet (crosses ε I) := by
  simp only [crosses,ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

theorem picksMeas [Fintype I] (i : I) : MeasurableSet (picks ε i) := by
  change MeasurableSet ({a : I → ℝ | 2*ε < a i} ∩ {a | ∀ j, j ≠ i → a j ≤ 2*ε})
  refine (measurableSet_lt measurable_const (measurable_pi_apply i)).inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply j) measurable_const

theorem picksUnique {a : I → ℝ} {i j : I} (hi : a ∈ picks ε i) (hj : a ∈ picks ε j) :
    i = j := by
  by_contra h
  exact hi.1.not_ge (hj.2 i h)

theorem picksCorrect {a v : I → ℝ} {i : I} (hs : 3*ε < v i)
    (ho : ∀ j, j ≠ i → v j ≤ ε) (he : ∀ j, |a j - v j| ≤ ε) : a ∈ picks ε i := by
  refine ⟨by linarith [(abs_le.mp (he i)).1],fun j hj => ?_⟩
  linarith [ho j hj,(abs_le.mp (he j)).2]

theorem noCrosses {a v : I → ℝ} (ho : ∀ j, v j ≤ ε) (he : ∀ j, |a j - v j| ≤ ε) :
    a ∉ crosses ε I := by
  rintro ⟨i,hi⟩
  linarith [ho i,(abs_le.mp (he i)).2]

theorem singlePick (a : Fin 1 → ℝ) : a ∈ picks ε 0 ↔ 2*ε < a 0 :=
  ⟨fun h => h.1,fun h => ⟨h,fun _ hj => (hj (Subsingleton.elim _ _)).elim⟩⟩

variable (A : Type) [MeasurableSpace A] (I : Type) [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I]

def pickEvent := {p : (I × A) × (I → ℝ) | p.2 ∈ picks ε p.1.1}

theorem pickEventMeas : MeasurableSet (pickEvent ε A I) := by
  have he : pickEvent ε A I =
      ⋃ i : I, MeasurableEquiv.prodAssoc ⁻¹' ({i} ×ˢ (univ : Set A) ×ˢ picks ε i) := by
    ext p
    simp [pickEvent]
    rfl
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableEquiv.prodAssoc.measurable
    ((measurableSet_singleton i).prod (MeasurableSet.univ.prod (picksMeas ε i)))

theorem pickFraction (a : I → ℝ) :
    uniformOn univ {i : I | a ∈ picks ε i} ≤
      (crosses ε I).indicator (fun _ => (1:ℝ≥0∞) / Fintype.card I) a := by
  by_cases h : ∃ i, a ∈ picks ε i
  · obtain ⟨i,hi⟩ := h
    have he : {j : I | a ∈ picks ε j} = {i} := by
      ext j
      exact ⟨fun hj => picksUnique ε hj hi,fun hj => (show j = i from hj).symm ▸ hi⟩
    rw [he,uniformOn_univ,Measure.count_singleton,indicator_of_mem
      (show a ∈ crosses ε I from ⟨i,hi.1⟩)]
  · have he : {i : I | a ∈ picks ε i} = ∅ := Set.eq_empty_of_forall_notMem
      (fun i hi => h ⟨i,hi⟩)
    rw [he,measure_empty]
    exact bot_le

end
end TrimmedKeyl487
