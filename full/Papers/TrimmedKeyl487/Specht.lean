import Papers.TrimmedKeyl487.Polytabloid

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

/-- 取逆后得到对位置编号的左作用。 -/
def placeAction (d : ℕ) (σ : Equiv.Perm (Fin n)) : CMatrix (Word d n) :=
  permutationMatrix n σ⁻¹

theorem placeOne (d n : ℕ) : placeAction d (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [placeAction,inv_one,permutationMatrix_one]

theorem placeMul (d : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    placeAction d (σ * τ) = placeAction d σ * placeAction d τ := by
  simp only [placeAction,_root_.mul_inv_rev,permutationMatrix_mul]

theorem placeUnitary (d : ℕ) (σ : Equiv.Perm (Fin n)) :
    (placeAction d σ)ᴴ * placeAction d σ = 1 :=
  permutationMatrix_conjTranspose_mul_self _ _

theorem placeFlag (h : Fin n → Fin (d+1)) (e : Slots h ≃ Fin n)
    (σ : Equiv.Perm (Fin n)) (X : CMatrix (Fin d)) :
    placeAction d σ *ᵥ wordFlag h e X = wordFlag h (e.trans σ) X := by
  rw [placeAction,permutationMatrix_mulVec]
  funext w
  have he : flagEquiv h e (permEquiv n σ⁻¹ w) = flagEquiv h (e.trans σ) w := by
    funext b j
    change tensorPowerEquiv n (permEquiv n σ⁻¹ w) _ = _
    rw [tensorPowerEquiv_permEquiv,inv_inv]
    rfl
  exact congrArg (flagAmplitude h X) he

variable {h : Fin n → Fin (d+1)}

def rowWord (e : Slots h ≃ Fin n) : Word d n :=
  (flagEquiv h e).symm (fun b => Fin.castLE (Nat.le_of_lt_succ (h b).isLt))

def rowVector (e : Slots h ≃ Fin n) : Word d n → ℂ :=
  Pi.single (rowWord e) 1

theorem rowWordEntry (e : Slots h ≃ Fin n) (b : Fin n) (j : Fin (h b).val) :
    tensorPowerEquiv n (rowWord e) (e ⟨b,j⟩) =
      Fin.castLE (Nat.le_of_lt_succ (h b).isLt) j :=
  congrFun (congrFun ((flagEquiv h e).apply_symm_apply
    (fun c => Fin.castLE (Nat.le_of_lt_succ (h c).isLt))) b) j

theorem rowVectorEntry (e : Slots h ≃ Fin n) (x : Word d n) :
    rowVector e x = ∏ b, ∏ i : Fin (h b).val, (1 : CMatrix (Fin d))
      (tensorPowerEquiv n x (e ⟨b,i⟩)) (Fin.castLE (Nat.le_of_lt_succ (h b).isLt) i) := by
  classical
  by_cases he : x = rowWord e
  · subst x
    rw [rowVector,Pi.single_eq_same]
    symm
    apply Finset.prod_eq_one
    intro b _
    apply Finset.prod_eq_one
    intro i _
    rw [rowWordEntry e b i,one_apply,ite_eq_left rfl]
  · have hn : flagEquiv h e x ≠ flagEquiv h e (rowWord e) := (flagEquiv h e).injective.ne he
    obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    change tensorPowerEquiv n x (e ⟨b,i⟩) ≠ tensorPowerEquiv n (rowWord e) (e ⟨b,i⟩) at hi
    rw [rowWordEntry] at hi
    rw [rowVector,Pi.single_eq_of_ne he]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [one_apply,ite_eq_right hi]

theorem placeRow (e : Slots h ≃ Fin n) (σ : Equiv.Perm (Fin n)) :
    placeAction d σ *ᵥ rowVector e = rowVector (e.trans σ) := by
  rw [placeAction,permutationMatrix_mulVec]
  funext w
  rw [rowVectorEntry,rowVectorEntry,tensorPowerEquiv_permEquiv,inv_inv]
  rfl

abbrev ColumnGroup (h : Fin n → Fin (d+1)) := ∀ b, Equiv.Perm (Fin (h b).val)

def columnPlace (e : Slots h ≃ Fin n) (τ : ColumnGroup h) : Equiv.Perm (Fin n) :=
  (e.symm.trans (Equiv.sigmaCongrRight τ)).trans e

theorem columnPlaceEntry (e : Slots h ≃ Fin n) (τ : ColumnGroup h)
    (b : Fin n) (i : Fin (h b).val) :
    columnPlace e τ (e ⟨b,i⟩) = e ⟨b,τ b i⟩ := by
  simp [columnPlace]

def columnSign (τ : ColumnGroup h) : ℂ := ∏ b, ((Equiv.Perm.sign (τ b) : ℤ) : ℂ)

def polytabloid (e : Slots h ≃ Fin n) : Word d n → ℂ :=
  ∑ τ : ColumnGroup h, columnSign τ • (placeAction d (columnPlace e τ) *ᵥ rowVector e)

theorem polytabloidFlag (e : Slots h ≃ Fin n) :
    polytabloid e = wordFlag h e 1 := by
  classical
  funext w
  unfold polytabloid
  rw [Finset.sum_apply]
  change _ = ∏ b, ((1 : CMatrix (Fin d)).submatrix (flagEquiv h e w b)
    (Fin.castLE (Nat.le_of_lt_succ (h b).isLt))).det
  simp_rw [Matrix.det_apply']
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Pi.smul_apply,smul_eq_mul,placeRow,rowVectorEntry,columnSign,Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro i _
  rw [Equiv.trans_apply,columnPlaceEntry e τ b i,submatrix_apply]
  rfl

def specht (a : Diagram d n) : Submodule ℂ (Word d n → ℂ) :=
  Submodule.span ℂ (Set.range (fun e : Slots (heights a) ≃ Fin n => polytabloid e))

theorem spechtHighest (a : Diagram d n) : specht a = highestSpace n (rows a) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    dsimp only
    rw [polytabloidFlag]
    have hm := wordFlagHighest (heights a) e
    rw [heightsRows] at hm
    exact hm
  · rw [← tableSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact Submodule.subset_span ⟨tableOrder t,polytabloidFlag _⟩

theorem spechtInvariant (a : Diagram d n) (σ : Equiv.Perm (Fin n))
    {x : Word d n → ℂ} (hx : x ∈ specht a) : placeAction d σ *ᵥ x ∈ specht a := by
  unfold specht at hx
  induction hx using Submodule.span_induction with
  | mem x he =>
    obtain ⟨e,rfl⟩ := he
    dsimp only
    rw [polytabloidFlag,placeFlag]
    exact Submodule.subset_span ⟨e.trans σ,polytabloidFlag _⟩
  | zero => rw [mulVec_zero]; exact (specht a).zero_mem
  | add x y _ _ hx hy => rw [mulVec_add]; exact (specht a).add_mem hx hy
  | smul c x _ hx => rw [mulVec_smul]; exact (specht a).smul_mem _ hx

theorem spechtCyclic (a : Diagram d n) (e : Slots (heights a) ≃ Fin n) :
    Submodule.span ℂ (Set.range (fun σ : Equiv.Perm (Fin n) =>
      placeAction d σ *ᵥ polytabloid e)) = specht a := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨σ,rfl⟩
    exact spechtInvariant a σ (Submodule.subset_span ⟨e,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    apply Submodule.subset_span
    refine ⟨e.symm.trans f,?_⟩
    dsimp only
    rw [polytabloidFlag,placeFlag,polytabloidFlag]
    congr 1
    ext i
    simp

end
end TrimmedKeyl487
