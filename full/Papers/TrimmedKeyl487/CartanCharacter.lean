import Papers.TrimmedKeyl487.UnitFlag

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

abbrev SplitIndex := ModelIndex (shortCols h K) × ModelIndex (longCols h K)

def realizesCartan (V : Matrix (SplitIndex h K) (ModelIndex h) ℂ) : Prop :=
  (∀ U : FlagUnitary d,
    (modelAction (shortCols h K) U.val ⊗ₖ modelAction (longCols h K) U.val) * V =
       V * modelAction h U.val) ∧
    V *ᵥ unitFlag h 1 =
      pairVector (unitFlag (shortCols h K) 1) (unitFlag (longCols h K) 1)

theorem cartanRealizes : realizesCartan h K (cartan h K) :=
  ⟨fun U => cartanIntertwine h K U.val,cartanUnitFlag h K 1⟩

theorem realizesOnFlag {V : Matrix (SplitIndex h K) (ModelIndex h) ℂ}
    (hv : realizesCartan h K V) (U : FlagUnitary d) :
    V *ᵥ unitFlag h U = pairVector (unitFlag (shortCols h K) U) (unitFlag (longCols h K) U) := by
  rw [← unitFlagAction h U,mulVec_mulVec,← hv.1 U,← mulVec_mulVec,hv.2,
    pairAction,unitFlagAction,unitFlagAction]

end
end TrimmedKeyl487
