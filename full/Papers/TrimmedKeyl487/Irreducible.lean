import Papers.TrimmedKeyl487.Alternating

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

def PlaceInvariant (L : Submodule ℂ (Word d n → ℂ)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) x, x ∈ L → placeAction d σ *ᵥ x ∈ L

theorem placeStar (d : ℕ) (σ : Equiv.Perm (Fin n)) : (placeAction d σ)ᴴ = placeAction d σ⁻¹ :=
  permutationMatrix_conjTranspose _ _

theorem placeOrth {L : Submodule ℂ (Word d n → ℂ)} (hi : PlaceInvariant L) :
    PlaceInvariant (orthSpace L) := by
  intro σ x hx y hy
  have he := hx _ (hi σ⁻¹ y hy)
  rwa [star_mulVec,placeStar,inv_inv,← dotProduct_mulVec] at he

theorem placeCyclicSub {L : Submodule ℂ (Word d n → ℂ)} (hi : PlaceInvariant L)
    (a : Diagram d n) (e : Slots (heights a) ≃ Fin n) (he : wordFlag (heights a) e 1 ∈ L) :
    specht a ≤ L := by
  rw [← spechtCyclic a e]
  apply Submodule.span_le.mpr
  rintro _ ⟨σ,rfl⟩
  rw [polytabloidFlag]
  exact hi σ _ he

theorem alternatingProjection {L : Submodule ℂ (Word d n → ℂ)} (hi : PlaceInvariant L)
    {h : Fin n → Fin (d+1)} {e : Slots h ≃ Fin n} {x y : Word d n → ℂ}
    (ha : AlternatingColumns e x) (hy : y ∈ L) (hr : x - y ∈ orthSpace L) :
    AlternatingColumns e y := by
  intro b i j hij
  let σ := Equiv.swap (e ⟨b,i⟩) (e ⟨b,j⟩)
  have hl := L.add_mem (hi σ y hy) hy
  have hm := (orthSpace L).add_mem (placeOrth hi σ _ hr) hr
  have he : placeAction d σ *ᵥ (x - y) + (x - y) = -(placeAction d σ *ᵥ y + y) := by
    rw [mulVec_sub,show placeAction d σ *ᵥ x = -x from ha b i j hij]
    abel
  rw [he,Submodule.neg_mem_iff] at hm
  exact eq_neg_of_add_eq_zero_left (dotProduct_star_self_eq_zero.mp (hm _ hl))

theorem spechtNonzero (a : Diagram d n) : specht a ≠ ⊥ := by
  rw [spechtHighest]
  exact (Submodule.ne_bot_iff _).mpr ⟨initialFlag a,initialHighest a,initialNotZero a⟩

theorem spechtIrreducible (a : Diagram d n) {L : Submodule ℂ (Word d n → ℂ)}
    (hi : PlaceInvariant L) (hle : L ≤ specht a) (hn : L ≠ ⊥) : L = specht a := by
  obtain ⟨t⟩ := standardNonempty a
  let y := (basisMatrix L * (basisMatrix L)ᴴ) *ᵥ tableVector t
  have hy : y ∈ L := by
    unfold y
    rw [← mulVec_mulVec]
    exact basisRange _ _
  have hr : tableVector t - y ∈ orthSpace L := orthResidual _ _
  have hny : y ≠ 0 := by
    intro hz
    rw [hz,sub_zero] at hr
    have hs := placeCyclicSub (placeOrth hi) a (tableOrder t) hr
    apply hn
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    exact dotProduct_star_self_eq_zero.mp (hs (hle hx) x hx)
  have hal : AlternatingColumns (tableOrder t) (tableVector t) := flagAlternating _ _
  have hw : Highest (rows a) y := by
    have hm := hle hy
    rw [spechtHighest] at hm
    exact hm
  have he := alternatingLine t hw.1 (alternatingProjection hi hal hy hr)
  have hc : y t.val ≠ 0 := fun hz => hny (he.trans (by rw [hz,zero_smul]))
  have ht := L.smul_mem (y t.val)⁻¹ hy
  have hv : tableVector t ∈ L := by
    rw [show (y t.val)⁻¹ • y = tableVector t from
      (congrArg (fun v => (y t.val)⁻¹ • v) he).trans (inv_smul_smul₀ hc _)] at ht
    exact ht
  exact le_antisymm hle (placeCyclicSub hi a (tableOrder t) hv)

end
end TrimmedKeyl487
