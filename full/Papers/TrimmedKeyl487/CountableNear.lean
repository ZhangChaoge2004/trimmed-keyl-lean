import Papers.TrimmedKeyl487.FixedList

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section

theorem countableNear {X E : Type} [MeasurableSpace X] [MetricSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : E → Prop} (hs : ∃ u, S u) {g : X → E} (hg : Measurable g) {η : ℝ} (he : 0 < η) :
    ∃ (u : ℕ → E) (b : X → ℕ), (∀ n, S (u n)) ∧ Measurable b ∧
      ∀ x, S (g x) → dist (u (b x)) (g x) < η := by
  classical
  let : Nonempty (Subtype S) := ⟨⟨hs.choose,hs.choose_spec⟩⟩
  let v := TopologicalSpace.denseSeq (Subtype S)
  let u := fun i => (v i).val
  let p := fun x i => dist (u i) (g x) < η
  let P := fun x i => (∃ j, p x j) → p x i
  have hP : ∀ x, ∃ i, P x i := by
    intro x
    by_cases h : ∃ j, p x j
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨0,fun e => (h e).elim⟩
  have hm (i : ℕ) : MeasurableSet {x | p x i} :=
    measurableSet_lt (measurable_const.dist hg) measurable_const
  have hM (i : ℕ) : MeasurableSet {x | P x i} := by
    have hh : MeasurableSet {x | ∃ j, p x j} := by
      simp only [ofPred_exists]
      exact MeasurableSet.iUnion hm
    simp only [P,imp_iff_not_or]
    exact hh.compl.union (hm i)
  refine ⟨u,fun x => Nat.find (hP x),fun i => (v i).property,measurable_find hP hM,?_⟩
  intro x hx
  apply Nat.find_spec (hP x)
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq (Subtype S))
    ⟨g x,hx⟩ η he
  rw [dist_comm] at hj
  exact ⟨j,hj⟩

variable {d m a : ℕ} {F ε : ℝ}

theorem nearPlanted (a : ℕ) (h : m ≤ d) (hm : 0 < m) (hf : (m : ℝ) ≤ F)
    (he : 0 < ε) :
    ∃ (u : ℕ → Fin a → CMatrix (Fin d)) (b : (Fin a → CMatrix (Fin m)) → ℕ),
      (∀ n, validList F (u n)) ∧ Measurable b ∧
      ∀ y, (∀ i, (y i).IsHermitian) →
        ∀ i, ‖u (b y) i - (7/8:ℝ) • plantedQuery h (y i)‖ ≤ ε/8 := by
  let g := fun y : Fin a → CMatrix (Fin m) => fun i => (7/8:ℝ) • plantedQuery h (y i)
  have hg : Continuous g := by
    unfold g
    apply continuous_pi
    intro i
    exact ((plantedContinuous h).comp (continuous_apply i)).const_smul (7/8:ℝ)
  have hs : ∃ A : Fin a → CMatrix (Fin d), validList F A :=
    ⟨_,plantedListValid h hm hf (y := fun _ => 0) fun _ => isHermitian_zero⟩
  have hη : 0 < ε/8 := by positivity
  obtain ⟨u,b,hu,hb,hs'⟩ := countableNear hs hg.measurable hη
  refine ⟨u,b,hu,hb,fun y hy i => ?_⟩
  have ha := (dist_pi_lt_iff hη).mp (hs' y (scaledListValid h hm hf hy)) i
  rw [dist_eq_norm] at ha
  exact ha.le

end
end TrimmedKeyl487
