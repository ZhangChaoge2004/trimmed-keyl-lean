import Papers.TrimmedKeyl487.RSKFiberMass

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

noncomputable def rskImageWeight (p : Fin d → ℝ) (a : Diagram d n) :=
  ∑ t : RSKImage a, rskTableWeight p t.val

theorem rskMassBound (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (a : Diagram d n) :
    rskProb p (fun w => rskDiagram w = a) ≤ (multiplicity a : ℝ) * rskImageWeight p a := by
  refine (rskMassEmbedding p hp a).trans_eq ?_
  rw [Fintype.sum_prod_type]
  change (∑ _ : StandardTableau a, rskImageWeight p a) = _
  rw [Finset.sum_const,Finset.card_univ,rskRecordingCount,nsmul_eq_mul]

end TrimmedKeyl487
