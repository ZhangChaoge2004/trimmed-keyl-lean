import Papers.TrimmedKeyl487.Coefficients
import Papers.TrimmedKeyl487.Unitary

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def highestSpace (n : ℕ) (lam : Fin d → ℕ) : Submodule ℂ (Word d n → ℂ) where
  carrier := {x | Highest lam x}
  zero_mem' := ⟨fun _ => by simp, fun _ _ _ => by simp⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨fun i => by rw [mulVec_add,hx.1 i,hy.1 i,smul_add],
      fun i j h => by rw [mulVec_add,hx.2 i j h,hy.2 i j h,add_zero]⟩
  smul_mem' := by
    intro a x hx
    exact ⟨fun i => by rw [mulVec_smul,hx.1 i, smul_comm],
      fun i j h => by rw [mulVec_smul,hx.2 i j h,smul_zero]⟩

theorem flipZero {ι : Type} [Fintype ι] {x y : ι → ℂ}
    (h : star x ⬝ᵥ y = 0) : star y ⬝ᵥ x = 0 := by
  have he := congrArg star h
  simpa [dotProduct,star_sum,star_mul] using he

theorem differentWeights {lam mu : Fin d → ℕ} {x y : Word d n → ℂ}
    (hx : WeightVector lam x) (hy : WeightVector mu y) (hne : lam ≠ mu) :
    star x ⬝ᵥ y = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  by_cases h : x w = 0
  · simp [h]
  · have hz : y w = 0 := by
      by_contra hn
      exact hne ((weightSupport.mp hx w h).symm.trans (weightSupport.mp hy w hn))
    rw [hz, mul_zero]

theorem orbitOrthogonal {lam mu : Fin d → ℕ} {x y : Word d n → ℂ}
    (hx : Highest lam x) (hy : Highest mu y) (h : star y ⬝ᵥ x = 0)
    {u v : Word d n → ℂ} (hu : u ∈ orbit x) (hv : v ∈ orbit y) : star v ⬝ᵥ u = 0 := by
  unfold orbit at hu hv
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨A,rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨B,rfl⟩ := hv
      obtain ⟨c,hc⟩ := highestGram n lam A B
      rw [hc x y mu hx hy, h, mul_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [star_add, add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [star_smul, smul_dotProduct, ha, smul_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]

theorem disjointHighest {lam mu : Fin d → ℕ} {x y : Word d n → ℂ}
    (hx : Highest lam x) (hy : Highest mu y) (hne : lam ≠ mu) :
    Disjoint (orbit x) (orbit y) := by
  apply Submodule.disjoint_def.mpr
  intro z hz hz'
  exact dotProduct_star_self_eq_zero.mp (orbitOrthogonal hx hy
    (differentWeights hy.1 hx.1 hne.symm) hz hz')

theorem highestUnique {lam mu : Fin d → ℕ} {x y : Word d n → ℂ}
    (hx : Highest lam x) (hy : Highest mu y) (hn : y ≠ 0) (hm : y ∈ orbit x) :
    lam = mu ∧ ∃ c : ℂ, c ≠ 0 ∧ y = c • x := by
  have hl : lam = mu := by
    by_contra he
    exact hn (Submodule.disjoint_def.mp (disjointHighest hx hy he) y hm (orbitSelf y))
  subst mu
  have hx0 : x ≠ 0 := by
    intro he
    have hp : star y ⬝ᵥ x = 0 := by simp [he]
    exact hn (dotProduct_star_self_eq_zero.mp (orbitOrthogonal hx hy hp hm (orbitSelf y)))
  let c := (star x ⬝ᵥ y) / (star x ⬝ᵥ x)
  let z := y - c • x
  have hz : Highest lam z :=
    (highestSpace n lam).sub_mem hy ((highestSpace n lam).smul_mem c hx)
  have hmz : z ∈ orbit x := (orbit x).sub_mem hm ((orbit x).smul_mem c (orbitSelf x))
  have he : star x ⬝ᵥ z = 0 := by
    unfold z c
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul,
      div_mul_cancel₀ _ (mt dotProduct_star_self_eq_zero.mp hx0), sub_self]
  have heq : y = c • x :=
    sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp
      (orbitOrthogonal hx hz (flipZero he) hmz (orbitSelf z)))
  exact ⟨rfl,c,fun hc => hn (by rw [heq,hc,zero_smul]),heq⟩

theorem orbitIrreducible {lam : Fin d → ℕ} {x : Word d n → ℂ} (hx : Highest lam x)
    {L : Submodule ℂ (Word d n → ℂ)} (hi : UnitaryInvariant L) (hle : L ≤ orbit x)
    (hn : L ≠ ⊥) : L = orbit x := by
  have ht := unitaryInvariantIff.mp hi
  obtain ⟨mu,_,_,y,hy,hne,hh⟩ := tensorHighest ht hn
  obtain ⟨_,c,hc,he⟩ := highestUnique hx hh hne (hle hy)
  have h := L.smul_mem c⁻¹ hy
  rw [he, inv_smul_smul₀ hc] at h
  exact le_antisymm hle (orbitMinimal ht h)

theorem orbitNonzero {x : Word d n → ℂ} (hx : x ≠ 0) : orbit x ≠ ⊥ :=
  (orbit x).ne_bot_iff.mpr ⟨x,orbitSelf x,hx⟩

def orthSpace {ι : Type} [Fintype ι] (L : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) where
  carrier := {x | ∀ y ∈ L, star y ⬝ᵥ x = 0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := by
    intro x y hx hy z hz
    rw [dotProduct_add, hx z hz, hy z hz, add_zero]
  smul_mem' := by
    intro a x hx z hz
    rw [dotProduct_smul, hx z hz, smul_zero]

theorem orthPreserves {L : Submodule ℂ (Word d n → ℂ)} (hi : TensorInvariant L) :
    TensorInvariant (orthSpace L) := by
  intro A x hx y hy
  have h := hx _ (hi Aᴴ y hy)
  rwa [star_mulVec, copiesStar, conjTranspose_conjTranspose, ← dotProduct_mulVec] at h

theorem orthResidual {ι : Type} [Fintype ι] (L : Submodule ℂ (ι → ℂ)) (x : ι → ℂ) :
    x - (basisMatrix L * (basisMatrix L)ᴴ) *ᵥ x ∈ orthSpace L := by
  intro y hy
  have he := congrArg (fun v : ι → ℂ => star v ⬝ᵥ x) (basisResolves L hy)
  change star ((basisMatrix L * (basisMatrix L)ᴴ) *ᵥ y) ⬝ᵥ x = star y ⬝ᵥ x at he
  rw [star_mulVec, conjTranspose_mul, conjTranspose_conjTranspose, ← dotProduct_mulVec] at he
  rw [dotProduct_sub, he, sub_self]

theorem orthZeroIff {ι : Type} [Fintype ι] (L : Submodule ℂ (ι → ℂ)) :
    orthSpace L = ⊥ ↔ L = ⊤ := by
  constructor
  · intro he
    apply top_unique
    intro x _
    have h := orthResidual L x
    rw [he,Submodule.mem_bot,sub_eq_zero] at h
    rw [h,← mulVec_mulVec]
    exact basisRange _ _
  · intro he
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    exact dotProduct_star_self_eq_zero.mp (hx x (by rw [he]; exact Submodule.mem_top))

theorem fullOfHighest {L : Submodule ℂ (Word d n → ℂ)} (hi : TensorInvariant L)
    (h : ∀ (lam : Fin d → ℕ), Antitone lam → ∑ i, lam i = n →
      ∀ x : Word d n → ℂ, Highest lam x → x ∈ L) :
    L = ⊤ := by
  apply (orthZeroIff L).mp
  by_contra hn
  obtain ⟨lam,hl,hs,x,hx,hne,hh⟩ := tensorHighest (orthPreserves hi) hn
  exact hne (dotProduct_star_self_eq_zero.mp (hx _ (h lam hl hs x hh)))

def allOrbits (d n : ℕ) : Submodule ℂ (Word d n → ℂ) :=
  Submodule.span ℂ {v | ∃ (lam : Fin d → ℕ), Antitone lam ∧ ∑ i, lam i = n ∧
    ∃ x : Word d n → ℂ, Highest lam x ∧ v ∈ orbit x}

theorem allOrbitsTop (d n : ℕ) : allOrbits d n = ⊤ := by
  apply fullOfHighest
  · intro A y hy
    unfold allOrbits at hy
    induction hy using Submodule.span_induction with
    | mem y he =>
      obtain ⟨lam,hl,hs,x,hx,hy⟩ := he
      exact Submodule.subset_span ⟨lam,hl,hs,x,hx,orbitPreserves x A y hy⟩
    | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx
  · intro lam hl hs x hx
    exact Submodule.subset_span ⟨lam,hl,hs,x,hx,orbitSelf x⟩

end
end TrimmedKeyl487
