import Papers.TrimmedKeyl487.RSKEncode

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

noncomputable def rskTableWeight (p : Fin d → ℝ) (t : List (List (Fin d))) : ℝ :=
  ((rskWord t).map p).prod

theorem rskTableWeightOfFn (p : Fin d → ℝ) (w : Fin n → Fin d) :
    rskTableWeight p (rskTable (ofFn w)) = rskWeight p w := by
  rw [rskTableWeight,← ((rskTablePerm (ofFn w)).map p).prod_eq,List.map_ofFn,List.prod_ofFn]
  rfl

theorem rskImageNonneg (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (t : RSKImage a) :
    0 ≤ rskTableWeight p t.val := by
  obtain ⟨w,he⟩ := t.property
  rw [← he,rskOutput,rskTableWeightOfFn]
  exact rskWeightNonneg p hp _

end TrimmedKeyl487
