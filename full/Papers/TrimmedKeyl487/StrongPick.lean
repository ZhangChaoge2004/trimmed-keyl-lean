import Papers.TrimmedKeyl487.TrialAccuracy

open MeasureTheory Set ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} (ε : ℝ)

def strongPicks (i : I) := {a : I → ℝ | 3*ε < a i ∧ ∀ j, j ≠ i → a j ≤ 2*ε}

theorem strongPickCorrect {a v : I → ℝ} {i : I} (hs : 4*ε < v i)
    (ho : ∀ j, j ≠ i → v j ≤ ε) (ha : a ∈ closeEstimates ε v) : a ∈ strongPicks ε i := by
  refine ⟨by linarith [(abs_le.mp (ha i)).1],fun j hj => ?_⟩
  linarith [ho j hj,(abs_le.mp (ha j)).2]

theorem strongPickSubset (he : 0 < ε) (i : I) : strongPicks ε i ⊆ picks ε i :=
  fun _ ha => ⟨by linarith [ha.1],ha.2⟩

theorem strongPickMeas [Fintype I] (i : I) : MeasurableSet (strongPicks ε i) := by
  change MeasurableSet ({a : I → ℝ | 3*ε < a i} ∩ {a | ∀ j, j ≠ i → a j ≤ 2*ε})
  refine (measurableSet_lt measurable_const (measurable_pi_apply i)).inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply j) measurable_const

theorem singleStrong (a : Fin 1 → ℝ) : a ∈ strongPicks ε 0 ↔ 3*ε < a 0 :=
  ⟨fun h => h.1,fun h => ⟨h,fun _ hj => (hj (Subsingleton.elim _ _)).elim⟩⟩

variable (A : Type) [MeasurableSpace A] (I : Type) [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I]

def strongEvent := {p : (I × A) × (I → ℝ) | p.2 ∈ strongPicks ε p.1.1}

theorem strongEventMeas : MeasurableSet (strongEvent ε A I) := by
  have he : strongEvent ε A I =
      ⋃ i : I, MeasurableEquiv.prodAssoc ⁻¹' ({i} ×ˢ (univ : Set A) ×ˢ strongPicks ε i) := by
    ext p
    simp [strongEvent]
    rfl
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableEquiv.prodAssoc.measurable
    ((measurableSet_singleton i).prod (MeasurableSet.univ.prod (strongPickMeas ε i)))

end
end TrimmedKeyl487
