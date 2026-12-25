import Papers.TrimmedKeyl487.JointBlocks

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ} {h : Fin n → Fin (d+1)}

def AlternatingColumns (e : Slots h ≃ Fin n) (x : Word d n → ℂ) : Prop :=
  ∀ (b : Fin n) (i j : Fin (h b).val), i ≠ j →
    placeAction d (Equiv.swap (e ⟨b,i⟩) (e ⟨b,j⟩)) *ᵥ x = -x

theorem swappedColumn (e : Slots h ≃ Fin n) (b : Fin n) (i j k : Fin (h b).val) :
    Equiv.swap (e ⟨b,i⟩) (e ⟨b,j⟩) (e ⟨b,k⟩) = e ⟨b,Equiv.swap i j k⟩ := by
  by_cases he : k = i
  · subst k
    simp
  by_cases hf : k = j
  · subst k
    simp
  rw [Equiv.swap_apply_of_ne_of_ne he hf]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun eq => he (eq_of_heq (Sigma.mk.inj_iff.mp (e.injective eq)).2))
    (fun eq => hf (eq_of_heq (Sigma.mk.inj_iff.mp (e.injective eq)).2))

theorem flagAlternating (e : Slots h ≃ Fin n) (X : CMatrix (Fin d)) :
    AlternatingColumns e (wordFlag h e X) := by
  classical
  intro b i j hij
  rw [placeFlag]
  let σ := Equiv.swap (e ⟨b,i⟩) (e ⟨b,j⟩)
  funext w
  let I := flagEquiv h e w
  let J := flagEquiv h (e.trans σ) w
  have hb : J b = I b ∘ Equiv.swap i j := by
    funext k
    exact congrArg (tensorPowerEquiv n w) (swappedColumn e b i j k)
  have hc (c : Fin n) (hne : c ≠ b) : J c = I c := by
    funext k
    apply congrArg (tensorPowerEquiv n w)
    exact Equiv.swap_apply_of_ne_of_ne
      (fun eq => hne (congrArg Sigma.fst (e.injective eq)))
      (fun eq => hne (congrArg Sigma.fst (e.injective eq)))
  let f := fun (K : FlagIndices h) c =>
    columnMinor (Nat.le_of_lt_succ (h c).isLt) X (K c)
  have hdet : f J b = -f I b := by
    let M := X.submatrix (I b) (Fin.castLE (Nat.le_of_lt_succ (h b).isLt))
    have he : X.submatrix (J b) (Fin.castLE (Nat.le_of_lt_succ (h b).isLt)) =
        M.submatrix (Equiv.swap i j) id := by rw [hb];rfl
    unfold f columnMinor
    rw [he,Matrix.det_permute,Equiv.Perm.sign_swap hij]
    simp [M]
  change (∏ c, f J c) = -(∏ c, f I c)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
    ← Finset.mul_prod_erase _ (f I) (Finset.mem_univ b),hdet,neg_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro c hc'
  unfold f
  rw [hc c (Finset.mem_erase.mp hc').1]

theorem alternatingLeading {x : Word d n → ℂ} {w : Word d n}
    (hx : Leading x w) {p q : Fin n} (hpq : p < q)
    (he : placeAction d (Equiv.swap q p) *ᵥ x = -x) :
    tensorPowerEquiv n w q < tensorPowerEquiv n w p := by
  let y := permEquiv n (Equiv.swap q p)⁻¹ w
  have hy : tensorPowerEquiv n y = fun k => tensorPowerEquiv n w (Equiv.swap q p k) := by
    unfold y
    rw [tensorPowerEquiv_permEquiv,inv_inv]
  have hs : x y = -x w := by
    rw [placeAction,permutationMatrix_mulVec] at he
    exact congrFun he w
  have hn : y ≠ w := by
    intro hh
    rw [hh] at hs
    exact hx.1 (CharZero.eq_neg_self_iff.mp hs)
  have hlt := (hx.2 y (hs.trans_ne (neg_ne_zero.mpr hx.1))).lt_of_ne
    (fun h => hn (wordNumberInj n h))
  obtain ⟨k,hk,hprior⟩ := firstLarger y w hlt
  simp only [hy] at hk
  by_cases hkp : k = p
  · subst k
    rwa [Equiv.swap_apply_right] at hk
  by_cases hkq : k = q
  · subst k
    have ht := hprior p hpq
    simp only [hy,Equiv.swap_apply_right] at ht
    rw [Equiv.swap_apply_left,ht] at hk
    exact (lt_irrefl _ hk).elim
  rw [Equiv.swap_apply_of_ne_of_ne hkq hkp] at hk
  exact (lt_irrefl _ hk).elim

theorem indexSum : ∀ n (w : Word d n),
    (∑ p, (tensorPowerEquiv n w p).val) = ∑ i, i.val * weight n w i
  | 0, _ => by simp [weight]
  | n+1, w => by
    rw [Fin.sum_univ_succ]
    change w.1.val + (∑ p, (tensorPowerEquiv n w.2 p).val) = _
    rw [indexSum n w.2]
    simp [weight,Nat.mul_add,Finset.sum_add_distrib]

theorem strictlySortedBound {l : ℕ} (f : Fin l → Fin d) (hs : StrictMono f) (i : Fin l) :
    i.val ≤ (f i).val := by
  obtain ⟨m,hm⟩ := i
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hv : m < l := by omega
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hv)
      (hs (show (⟨m,hv⟩ : Fin l) < ⟨m+1,hm⟩ by simp)))


variable {a : Diagram d n}

theorem alternatingTop (t : StandardTableau a) {x : Word d n → ℂ} {w : Word d n}
    (hw : WeightVector (rows a) x) (ha : AlternatingColumns (tableOrder t) x)
    (hx : Leading x w) : w = t.val := by
  have hs (b : Fin n) : StrictMono (flagEquiv (heights a) (tableOrder t) w b) := by
    intro i j hij
    exact alternatingLeading hx (orderDecreasing t b hij) (ha b i j hij.ne)
  have hle (p : Fin n) (_ : p ∈ Finset.univ) :
      (tensorPowerEquiv n t.val p).val ≤ (tensorPowerEquiv n w p).val := by
    obtain ⟨⟨b,i⟩,rfl⟩ := (tableOrder t).surjective p
    rw [orderLetter]
    exact strictlySortedBound _ (hs b) i
  have he : (∑ p, (tensorPowerEquiv n t.val p).val) =
      ∑ p, (tensorPowerEquiv n w p).val := by
    rw [indexSum,indexSum,t.property.1,weightSupport.mp hw _ hx.1]
  apply (tensorPowerEquiv n).injective
  funext p
  exact Fin.ext (((Finset.sum_eq_sum_iff_of_le hle).mp he p (Finset.mem_univ p)).symm)

theorem alternatingLine (t : StandardTableau a) {x : Word d n → ℂ}
    (hw : WeightVector (rows a) x) (ha : AlternatingColumns (tableOrder t) x) :
    x = x t.val • tableVector t := by
  let y := x - x t.val • tableVector t
  have hwy : WeightVector (rows a) y := by
    intro i
    unfold y
    rw [mulVec_sub,mulVec_smul,hw i,(tableHighest t).1 i,smul_sub,smul_comm (x t.val)]
  have hay : AlternatingColumns (tableOrder t) y := by
    intro b i j hij
    have hv : AlternatingColumns (tableOrder t) (tableVector t) := flagAlternating _ _
    unfold y
    rw [mulVec_sub,mulVec_smul,ha b i j hij,hv b i j hij,smul_neg,neg_sub_neg,neg_sub]
  apply sub_eq_zero.mp
  change y = 0
  by_contra hn
  obtain ⟨w,hh⟩ := leadingExists hn
  have he := alternatingTop t hwy hay hh
  apply hh.1
  rw [he]
  simp [y,tableDiagonal]

end
end TrimmedKeyl487
