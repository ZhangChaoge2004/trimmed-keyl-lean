import Papers.TrimmedKeyl487.RSKIndexQuotient
import Mathlib.Data.Fin.Tuple.Sort

namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ}

def rskReverseOrder (w : Fin n → Fin d) : Equiv.Perm (Fin n) :=
  Tuple.sort (OrderDual.toDual ∘ w)

theorem rskReverseAntitone (w : Fin n → Fin d) :
    Antitone (w ∘ rskReverseOrder w) :=
  Tuple.monotone_sort (OrderDual.toDual ∘ w)

theorem rskReverseUnique (w : Fin n → Fin d) (σ : Equiv.Perm (Fin n)) :
    StrictAnti (w ∘ σ) ↔ (List.ofFn w).Nodup ∧ σ = rskReverseOrder w := by
  constructor
  · intro h
    have hin : Function.Injective w := by
      rw [← List.nodup_ofFn,← (σ.ofFn_comp_perm w).nodup_iff]
      exact List.nodup_ofFn.mpr h.injective
    have he := Tuple.unique_antitone h.antitone (rskReverseAntitone w)
    exact ⟨List.nodup_ofFn.mpr hin,Equiv.ext fun i => hin (congrFun he i)⟩
  · rintro ⟨hd,rfl⟩
    exact (rskReverseAntitone w).strictAnti_of_injective
      ((List.nodup_ofFn.mp hd).comp (rskReverseOrder w).injective)

end TrimmedKeyl487
