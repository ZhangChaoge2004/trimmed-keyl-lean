import Papers.TrimmedKeyl487.RSKTableWeight

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskFiberMass (p : Fin d → ℝ) (a : Diagram d n) :
    rskProb p (fun w => rskDiagram w = a) = ∑ w : RSKFiber a, rskWeight p w.val := by
  let s := Finset.univ.filter (fun w : Fin n → Fin d => rskDiagram w = a)
  have hs (w : Fin n → Fin d) : w ∈ s ↔ rskDiagram w = a := by simp [s]
  rw [← Finset.sum_subtype s hs (rskWeight p)]
  unfold s rskProb
  rw [Finset.sum_filter]

theorem rskMassEmbedding (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (a : Diagram d n) :
    rskProb p (fun w => rskDiagram w = a) ≤
      ∑ z : StandardTableau a × RSKImage a, rskTableWeight p z.2.val := by
  let e : RSKFiber a ↪ StandardTableau a × RSKImage a := ⟨rskEncode a,rskEncodeInjective a⟩
  have hle : (∑ z ∈ Finset.univ.map e, rskTableWeight p z.2.val) ≤
      ∑ z : StandardTableau a × RSKImage a, rskTableWeight p z.2.val :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => rskImageNonneg p hp z.2)
  rw [rskFiberMass]
  rw [Finset.sum_map] at hle
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun w _ =>
    (rskTableWeightOfFn p w.val).symm)) hle

end TrimmedKeyl487
