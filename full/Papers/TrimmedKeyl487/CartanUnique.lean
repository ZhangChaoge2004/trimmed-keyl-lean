import Papers.TrimmedKeyl487.CartanCharacter
import Papers.TrimmedKeyl487.UnitFlagExt

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

theorem cartanUnique (V : Matrix (SplitIndex h K) (ModelIndex h) ℂ) :
    realizesCartan h K V ↔ V = cartan h K := by
  constructor
  · intro hv
    apply unitFlagExt
    intro U
    exact (realizesOnFlag h K hv U).trans (cartanUnitFlag h K U).symm
  · rintro rfl
    exact cartanRealizes h K

theorem cartanExistsUnique :
    ∃! V : Matrix (SplitIndex h K) (ModelIndex h) ℂ, Vᴴ * V = 1 ∧ realizesCartan h K V :=
  ⟨cartan h K,⟨cartanIso h K,cartanRealizes h K⟩,fun V hv => (cartanUnique h K V).mp hv.2⟩

end
end TrimmedKeyl487
