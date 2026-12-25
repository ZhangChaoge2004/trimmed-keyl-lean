import Papers.TrimmedKeyl487.SignOpTail

open Finset Classical Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {Ω : Type} [Fintype Ω]

theorem chanceCard (P : Ω → Prop) [Fintype {x // P x}] :
    finiteChance P = (Fintype.card {x // P x} : ℝ) / Fintype.card Ω := by
  rw [finiteChance,Fintype.expect_eq_sum_div_card,Fintype.card_subtype,← Finset.sum_filter]
  simp

theorem chanceNot [Nonempty Ω] (P : Ω → Prop) :
    finiteChance (fun x => ¬ P x) = 1 - finiteChance P := by
  rw [eq_sub_iff_add_eq,finiteChance,finiteChance,← Finset.expect_add_distrib,
    ← Fintype.expect_const (ι := Ω) (1:ℝ)]
  apply Finset.expect_congr rfl
  intro x _
  by_cases hp : P x <;> simp [hp]

theorem chanceNonempty (P : Ω → Prop) (hp : 0 < finiteChance P) : Nonempty {x // P x} := by
  rw [chanceCard] at hp
  by_contra hn
  rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hn),Nat.cast_zero,zero_div] at hp
  exact lt_irrefl _ hp

theorem chanceConditionPair [Nonempty Ω] (P : Ω → Prop) [Fintype {x // P x}]
    (hp : 1/2 ≤ finiteChance P) (R : Ω × Ω → Prop) :
    finiteChance (fun z : {x // P x} × {x // P x} => R (z.1,z.2)) ≤
      4 * finiteChance R := by
  let S := {x // P x}
  let T := {z : S × S // R (z.1,z.2)}
  let U := {z : Ω × Ω // R z}
  let f : T → U := fun z => ⟨(z.val.1,z.val.2),z.property⟩
  have hi : Function.Injective f := by
    intro a b h
    have he := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Subtype.ext (congrArg Prod.snd he)))
  have hs : Nonempty S := chanceNonempty P (by linarith)
  have h0 : 0 < (Fintype.card Ω:ℝ) := by positivity
  have h1 : 0 < (Fintype.card S:ℝ) := by positivity
  rw [chanceCard,le_div_iff₀ h0] at hp
  have hh : (Fintype.card Ω:ℝ) ≤ 2*Fintype.card S := by linarith
  have hc : (Fintype.card T:ℝ) ≤ Fintype.card U := by
    exact_mod_cast Fintype.card_le_of_injective f hi
  rw [chanceCard,chanceCard,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
    ← mul_div_assoc,div_le_div_iff₀ (mul_pos h1 h1) (mul_pos h0 h0)]
  calc
    _ ≤ (Fintype.card U:ℝ) * ((2*Fintype.card S)*(2*Fintype.card S)) :=
      mul_le_mul hc (mul_le_mul hh hh h0.le (by positivity)) (by positivity) (by positivity)
    _ = _ := by change _ = 4*(Fintype.card U:ℝ)*(Fintype.card S* (Fintype.card S:ℝ)); ring

variable {m s : ℕ}

def goodSign (x : SignWord m s) := ‖signMat x‖ ≤ 10

theorem goodSignMass (hm : 0 < m) (hsm : s ≤ m) :
    1/2 < finiteChance (goodSign (m := m) (s := s)) := by
  have h := (signOpTail hm hsm).1.trans_lt (signOpTail hm hsm).2
  have he := chanceNot (goodSign (m := m) (s := s))
  simp only [goodSign,not_le] at he ⊢
  linarith

theorem goodTraceTail (hm : 0 < m) (hs : 0 < s) (hsm : s ≤ m) :
    finiteChance (fun z : {x : SignWord m s // goodSign x} × {x : SignWord m s // goodSign x} =>
      (1/2:ℝ) < ((signMat z.1.val)ᵀ * signMat z.2.val).trace / (s:ℝ)) ≤
      4*Real.exp (-(↑(m*s):ℝ)/8) :=
  (chanceConditionPair _ (goodSignMass hm hsm).le
    (fun p => (1/2:ℝ) < ((signMat p.1)ᵀ * signMat p.2).trace / (s:ℝ))).trans
    (mul_le_mul_of_nonneg_left (independentTraceTail hm hs) (by norm_num))

end
end TrimmedKeyl487
