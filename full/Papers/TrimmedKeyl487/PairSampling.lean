import Papers.TrimmedKeyl487.SignGood
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod

open Finset Classical
open scoped BigOperators
namespace TrimmedKeyl487
noncomputable section
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]

theorem pairCoordinateLaw {i j : I} (hij : i ≠ j) (P : Ω × Ω → Prop) :
    finiteChance (fun x : I → Ω => P (x i,x j)) = finiteChance P := by
  let J := {k : I // k ≠ i}
  let j' : J := ⟨j,hij.symm⟩
  let K := {k : J // k ≠ j'}
  let e : (I → Ω) ≃ (Ω × Ω) × (K → Ω) :=
    ((Equiv.funSplitAt i Ω).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.funSplitAt j' Ω))).trans
        (Equiv.prodAssoc _ _ _).symm
  unfold finiteChance
  refine (Fintype.expect_equiv e _ (fun z => if P z.1 then (1:ℝ) else 0)
    (fun _ => rfl)).trans ?_
  rw [← Finset.univ_product_univ,Finset.expect_product]
  refine Finset.expect_congr rfl fun p _ => ?_
  exact Fintype.expect_const (ι := K → Ω) (if P p then (1:ℝ) else 0)

variable {H : ℕ}

theorem anyPairLaw (H : ℕ) (R : Ω × Ω → Prop) :
    finiteChance (fun x : Fin H → Ω => ∃ i j, i < j ∧ R (x i,x j)) ≤
      (H.choose 2 : ℝ) * finiteChance R := by
  let S := Finset.univ.filter (fun p : Fin H × Fin H => p.1 < p.2)
  let P := fun (p : Fin H × Fin H) (x : Fin H → Ω) => R (x p.1,x p.2)
  have h : ∀ x : Fin H → Ω, (∃ i j, i < j ∧ R (x i,x j)) → ∃ p ∈ S, P p x := by
    rintro x ⟨i,j,hij,h⟩
    exact ⟨(i,j),Finset.mem_filter.mpr ⟨mem_univ _,hij⟩,h⟩
  refine (chanceMono h).trans ((chanceUnion _ _).trans_eq ?_)
  have hc : S.card = H.choose 2 := by
    unfold S
    rw [Fintype.card_product_filter_lt,Fintype.card_fin]
  rw [← hc,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun p hp => ?_
  exact pairCoordinateLaw (Finset.mem_filter.mp hp).2.ne R

theorem avoidPairs (H : ℕ) (R : Ω × Ω → Prop)
    (hp : (H.choose 2 : ℝ)*finiteChance R < 1) :
    ∃ x : Fin H → Ω, ∀ i j, i < j → ¬ R (x i,x j) := by
  have h := (anyPairLaw H R).trans_lt hp
  have he := chanceNot (fun x : Fin H → Ω => ∃ i j, i < j ∧ R (x i,x j))
  obtain ⟨x,hx⟩ := chanceNonempty _ (show 0 <
    finiteChance (fun x : Fin H → Ω => ¬ ∃ i j, i < j ∧ R (x i,x j)) by rw [he]; linarith)
  exact ⟨x,fun i j hij h => hx ⟨i,j,hij,h⟩⟩

end
end TrimmedKeyl487
