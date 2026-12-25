import Papers.TrimmedKeyl487.ExcitationCount

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n h : ℕ}

abbrev LowProfile (α : Type) [Fintype α] [DecidableEq α] (n h : ℕ) :=
  {p : TensorPowerProfile (Option α) n // profileWeight p ≤ h}

def padProfile (p : LowProfile α n h) : TensorPowerProfile (Option α) h :=
  (TensorPowerProfile.equivWeakCompositions (a := Option α) (n := h)).symm
    ⟨fun z => match z with
        | none => h - profileWeight p.1
        | some i => p.1.1 (some i), by
      rw [Fintype.sum_option]
      exact Nat.sub_add_cancel p.2⟩

theorem padProfile_injective : Function.Injective (padProfile (α := α) (n := n) (h := h)) := by
  intro p q he
  have hs (i : α) : p.1.1 (some i) = q.1.1 (some i) :=
    congrArg (fun r : TensorPowerProfile (Option α) h => r.1 (some i)) he
  have hw : profileWeight p.1 = profileWeight q.1 :=
    Finset.sum_congr rfl fun i _ => hs i
  apply Subtype.ext
  apply Subtype.ext
  funext z
  cases z with
  | some i => exact hs i
  | none =>
    have hp := profileTotal p.1
    rw [hw] at hp
    exact Nat.add_right_cancel (hp.trans (profileTotal q.1).symm)

theorem lowProfileCard (α : Type) [Fintype α] [DecidableEq α] (n h : ℕ) :
    Fintype.card (LowProfile α n h) ≤ (Fintype.card α + h).choose h := by
  refine (Fintype.card_le_of_injective padProfile padProfile_injective).trans_eq ?_
  rw [tensorPowerProfile_card_eq_choose,Fintype.card_option]
  congr 1
  omega

end
end TrimmedKeyl487
