import Papers.TrimmedKeyl487.TopPlane
import Mathlib.Topology.Maps.Proper.Basic

open QIT Matrix MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] rotationCompact
variable {m f : ℕ} (h : f < m)

def bestGraph (C : Set (CMatrix (Fin m))) : Set (CMatrix (Fin m) × Rotation m) :=
  {p | randomProjector h.le p.2 ∈ C ∧
    ∀ Q : CMatrix (Fin m), isPlane f Q →
      (Q * p.1).trace.re ≤ (randomProjector h.le p.2 * p.1).trace.re}

theorem bestClosed {C : Set (CMatrix (Fin m))} (hc : IsClosed C) : IsClosed (bestGraph h C) := by
  have hs : IsClosed {p : CMatrix (Fin m) × Rotation m | randomProjector h.le p.2 ∈ C} :=
    hc.preimage ((outerContinuous h.le).comp continuous_snd)
  have he : bestGraph h C =
      {p : CMatrix (Fin m) × Rotation m | randomProjector h.le p.2 ∈ C} ∩
        ⋂ Q : {Q : CMatrix (Fin m) // isPlane f Q},
          {p | (Q.val * p.1).trace.re ≤ (randomProjector h.le p.2 * p.1).trace.re} := by
    ext p
    simp only [bestGraph,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Subtype.forall]
  rw [he]
  apply hs.inter
  apply isClosed_iInter
  intro Q
  exact isClosed_le
    (Complex.continuous_re.comp (continuous_const.matrix_mul continuous_fst).matrix_trace)
    (Complex.continuous_re.comp (((outerContinuous h.le).comp continuous_snd).matrix_mul
      continuous_fst).matrix_trace)

theorem topClosedPreimage (C : Set (CMatrix (Fin m))) :
    topPlane h ⁻¹' C =
      (simpleHerm m ∩ (Prod.fst '' bestGraph h C)) ∪
      ((simpleHerm m)ᶜ ∩ ((fun _ : CMatrix (Fin m) => randomProjector h.le 1) ⁻¹' C)) := by
  ext X
  simp only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff]
  by_cases hx : X ∈ simpleHerm m
  · simp only [hx,true_and,not_true_eq_false,false_and,or_false]
    constructor
    · intro hc
      obtain ⟨U,he⟩ := topRotation h X
      refine ⟨(X,U),⟨?_,?_⟩,rfl⟩
      · exact he ▸ hc
      · change ∀ Q, isPlane f Q → (Q * X).trace.re ≤ (randomProjector h.le U * X).trace.re
        rw [← he]
        exact (topMax h hx).2
    · rintro ⟨⟨Y,U⟩,⟨hc,hm⟩,he⟩
      change Y = X at he
      subst Y
      have hu : maximizesPlane f X (randomProjector h.le U) := ⟨randomPlane _ _,hm⟩
      rw [maximizerUnique h hx.1 hx.2 (topMax h hx) hu]
      exact hc
  · simp [hx,topPlane]

theorem topMeasurable : Measurable (topPlane h) := by
  let : NeZero m := ⟨(Nat.zero_lt_of_lt h).ne'⟩
  apply measurable_of_isClosed
  intro C hc
  rw [topClosedPreimage]
  exact ((simpleMeasurable m).inter
    (isClosedMap_fst_of_compactSpace _ (bestClosed h hc)).measurableSet).union
      ((simpleMeasurable m).compl.inter (measurable_const hc.measurableSet))

end
end TrimmedKeyl487
