import Papers.TrimmedKeyl487.ContentLead
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

private theorem infMembership {α β : Type} [Fintype β] [DecidableEq β]
    (S : α → Finset β) (t : Finset α) (y : β) : y ∈ t.inf S ↔ ∀ i ∈ t, y ∈ S i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp [Finset.inf_insert,ih]

def skips (i : Fin n) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (fun w => ∀ j, w j ≠ i)

theorem visitsAll (w : Fin n → Fin n) :
    w ∈ Finset.univ.inf (fun i => (skips i)ᶜ) ↔ Function.Surjective w := by
  simp [infMembership,skips,Function.Surjective]

theorem avoidsExactly (w : Fin n → Fin n) (t : Finset (Fin n)) :
    w ∈ t.inf skips ↔ ∀ j, w j ∉ t := by
  simp only [infMembership,skips,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h j hj => h (w j) hj j rfl,fun h i hi j he => h j (he.symm ▸ hi)⟩

theorem sumVisits (f : (Fin n → Fin n) → ℂ) :
    (∑ σ : Equiv.Perm (Fin n), f σ) =
      ∑ w ∈ Finset.univ.inf (fun i => (skips i)ᶜ), f w := by
  refine Finset.sum_bij (fun σ _ => ⇑σ) (fun σ _ => (visitsAll _).mpr σ.surjective)
    (fun σ _ τ _ h => Equiv.ext (congrFun h)) ?_ (fun _ _ => rfl)
  intro w hw
  let e := Equiv.ofBijective w ((Fintype.bijective_iff_surjective_and_card w).mpr
    ⟨(visitsAll w).mp hw,rfl⟩)
  exact ⟨e,Finset.mem_univ _,rfl⟩

theorem sumAvoids (f : Fin n → Fin n → ℂ) (t : Finset (Fin n)) :
    (∑ w ∈ t.inf skips, ∏ i, f i (w i)) =
      ∏ i, ∑ j : Fin n, if j ∉ t then f i j else 0 := by
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_ite_zero]
  have h : t.inf skips = Finset.univ.filter (fun w : Fin n → Fin n => ∀ j, w j ∉ t) := by
    ext w
    simp only [avoidsExactly,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [h,Finset.sum_filter]
  simp only [Finset.mem_univ,forall_const]

theorem sumPermProducts (f : Fin n → Fin n → ℂ) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i, f i (σ i)) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℤ)^t.card • ∏ i, ∑ j : Fin n, if j ∉ t then f i j else 0 := by
  rw [sumVisits (fun w => ∏ i, f i (w i)),Finset.inclusion_exclusion_sum_inf_compl]
  exact Finset.sum_congr rfl fun t _ => congrArg ((-1 : ℤ)^t.card • ·) (sumAvoids f t)

def symCopies (F : Fin n → CMatrix (Fin d)) : CMatrix (Word d n) :=
  fun x y => ∑ σ : Equiv.Perm (Fin n), ∏ i,
    F (σ i) (tensorPowerEquiv n x i) (tensorPowerEquiv n y i)

theorem symCopiesExpansion (F : Fin n → CMatrix (Fin d)) :
    symCopies F = ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℤ)^t.card •
      tensorPowMatrix (∑ j, if j ∉ t then F j else 0) n := by
  ext x y
  rw [symCopies,Matrix.sum_apply]
  simp only [Matrix.smul_apply,copiesEntry,Matrix.sum_apply,Matrix.ite_apply,Matrix.zero_apply]
  exact sumPermProducts (fun i j => F j (tensorPowerEquiv n x i) (tensorPowerEquiv n y i))

theorem symCopiesOrbit (F : Fin n → CMatrix (Fin d)) (v : Word d n → ℂ) :
    symCopies F *ᵥ v ∈ orbit v := by
  rw [symCopiesExpansion,Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [smul_mulVec,← Int.cast_smul_eq_zsmul ℂ]
  exact Submodule.smul_mem _ _ (orbitVector _ _)

end
end TrimmedKeyl487
