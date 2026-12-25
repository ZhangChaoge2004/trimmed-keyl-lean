import Papers.TrimmedKeyl487.Flag
import Mathlib.Data.Fintype.Fin
import Mathlib.Analysis.SpecialFunctions.Exp

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d k n r : ℕ}

theorem initialCount (p : Fin d → Prop) [DecidablePred p]
    (hp : ∀ i j, i ≤ j → p j → p i) (i : Fin d) :
    i.val < (Finset.univ.filter p).card ↔ p i := by
  constructor
  · intro hi
    by_contra hn
    have h : Finset.univ.filter p ⊆ Finset.Iio i := by
      intro j hj
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun he => hn (hp _ _ he (Finset.mem_filter.mp hj).2))
    exact hi.not_ge ((Finset.card_le_card h).trans_eq (Fin.card_Iio _))
  · intro hi
    have h : Finset.Iic i ⊆ Finset.univ.filter p := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp j i (Finset.mem_Iic.mp hj) hi⟩
    have hx := Finset.card_le_card h
    rw [Fin.card_Iic] at hx
    exact hx

def columns (k : ℕ) (lam : Fin d → ℕ) (b : Fin k) : Fin (d+1) :=
  ⟨(Finset.univ.filter (fun i => b.val < lam i)).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩

theorem columnsAntitone (k : ℕ) (lam : Fin d → ℕ) : Antitone (columns k lam) := by
  intro a b hab
  apply Fin.le_def.mpr
  simp only [columns]
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_lt (show a.val ≤ b.val from hab)
    (Finset.mem_filter.mp hi).2⟩

theorem columnBox (lam : Fin d → ℕ) (hl : Antitone lam) (i : Fin d) (b : Fin k) :
    i.val < (columns k lam b).val ↔ b.val < lam i := by
  exact initialCount (fun j => b.val < lam j) (fun _ _ h hj => hj.trans_le (hl h)) i

theorem rowRecover (lam : Fin d → ℕ) (hl : Antitone lam) (hn : ∑ i, lam i = n) :
    rowSize (columns n lam) = lam := by
  funext i
  have h : lam i ≤ n :=
    (Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hn
  unfold rowSize
  simp only [columnBox lam hl, Fin.card_filter_val_lt, min_eq_right h]

theorem rowSizeAntitone (h : Fin k → Fin (d+1)) : Antitone (rowSize h) := by
  intro i j hij
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun b _ hb =>
    lt_of_le_of_lt (show i.val ≤ j.val from hij) hb))

theorem boxesByRows (h : Fin k → Fin (d+1)) : ∑ i, rowSize h i = ∑ b, (h b).val := by
  calc
    _ = ∑ i : Fin d, ∑ b, if i.val < (h b).val then 1 else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id, rowSize]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ (h b).isLt)]
      rfl

theorem columnsSize (lam : Fin d → ℕ) (hl : Antitone lam) (hn : ∑ i, lam i = n) :
    ∑ b, (columns n lam b).val = n := by
  rw [← boxesByRows, rowRecover lam hl hn, hn]

theorem columnRecover (h : Fin k → Fin (d+1)) (hh : Antitone h) :
    columns k (rowSize h) = h := by
  funext b
  apply Fin.ext
  have hm (i : Fin d) : b.val < rowSize h i ↔ i.val < (h b).val :=
    initialCount (fun j => i.val < (h j).val) (fun _ _ hab hj =>
      lt_of_lt_of_le hj (hh hab)) b
  simp only [columns, hm, Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ (h b).isLt)]

def rowAt (h : Fin k → Fin (d+1)) (i : ℕ) :=
  (Finset.univ.filter (fun b => i < (h b).val)).card

theorem rowAtPadding (h : Fin k → Fin (d+1)) (K : ℕ) (hk : d ≤ K) : rowAt h K = 0 := by
  apply Finset.card_eq_zero.mpr
  exact Finset.filter_false_of_mem (fun b _ => not_lt.mpr ((Nat.le_of_lt_succ (h b).isLt).trans hk))

theorem rowAtBound (h : Fin k → Fin (d+1)) (K : ℕ) : rowAt h K ≤ k :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem isLong (h : Fin k → Fin (d+1)) (hh : Antitone h) (K : ℕ) (b : Fin k) :
    b.val < rowAt h K ↔ K < (h b).val :=
  initialCount (fun j => K < (h j).val) (fun _ _ hab hj => lt_of_lt_of_le hj (hh hab)) b

def longCols (h : Fin k → Fin (d+1)) (K : ℕ) (b : Fin (rowAt h K)) : Fin (d+1) :=
  h (Fin.castLE (rowAtBound h K) b)

def shortCols (h : Fin k → Fin (d+1)) (K : ℕ) (b : Fin (k - rowAt h K)) : Fin (d+1) :=
  h ⟨rowAt h K + b.val, by omega⟩

theorem longHeight (h : Fin k → Fin (d+1)) (hh : Antitone h) (K : ℕ) (b : Fin (rowAt h K)) :
    K < (longCols h K b).val := (isLong h hh K _).mp b.isLt

theorem shortHeight (h : Fin k → Fin (d+1)) (hh : Antitone h) (K : ℕ)
    (b : Fin (k - rowAt h K)) : (shortCols h K b).val ≤ K := by
  unfold shortCols
  apply le_of_not_gt
  intro he
  have := (isLong h hh K _).mpr he
  simp at this

theorem longRow (h : Fin k → Fin (d+1)) (hh : Antitone h) (K i : ℕ) :
    rowAt (longCols h K) i = min (rowAt h i) (rowAt h K) := by
  have he (b : Fin (rowAt h K)) : i < (longCols h K b).val ↔ b.val < rowAt h i :=
    (isLong h hh i (Fin.castLE (rowAtBound h K) b)).symm
  change (Finset.univ.filter (fun b => i < (longCols h K b).val)).card = _
  simp only [he, Fin.card_filter_val_lt, min_comm]

theorem shortRow (h : Fin k → Fin (d+1)) (hh : Antitone h) (K i : ℕ) :
    rowAt (shortCols h K) i = rowAt h i - rowAt h K := by
  have he (b : Fin (k - rowAt h K)) :
      i < (shortCols h K b).val ↔ b.val < rowAt h i - rowAt h K := by
    unfold shortCols
    rw [← isLong h hh i]
    simp only
    omega
  change (Finset.univ.filter (fun b => i < (shortCols h K b).val)).card = _
  simp only [he, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le_sub_right (rowAtBound h i) _)]

theorem trimAdd (h : Fin k → Fin (d+1)) (hh : Antitone h) (K i : ℕ) :
    rowAt h i = rowAt (shortCols h K) i + rowAt (longCols h K) i := by
  rw [shortRow h hh, longRow h hh]
  omega

theorem trimmedRowBound (h : Fin k → Fin (d+1)) (hh : Antitone h) (K : ℕ) :
    rowCount (shortCols h K) ≤ min K (rowCount h) := by
  refine le_min (rowCountBound _ (shortHeight h hh K)) (Finset.card_le_card ?_)
  intro i hi
  have ht : 0 < rowAt (shortCols h K) i.val := (Finset.mem_filter.mp hi).2
  rw [shortRow h hh] at ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < rowAt h i.val by omega⟩

def discarded (h : Fin k → Fin (d+1)) (K : ℕ) := ∑ b, (longCols h K b).val

theorem discardedRows (h : Fin k → Fin (d+1)) (hh : Antitone h) (K : ℕ) :
    discarded h K = ∑ i : Fin d, min (rowSize h i) (rowAt h K) := by
  unfold discarded
  rw [← boxesByRows]
  exact Finset.sum_congr rfl (fun i _ => longRow h hh K i.val)

theorem discardedLower (h : Fin k → Fin (d+1)) (hh : Antitone h) (K : ℕ) :
    rowAt h K * (K+1) ≤ discarded h K := by
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ : Fin (rowAt h K) => K+1) (g := fun b => (longCols h K b).val)
    (fun b _ => longHeight h hh K b)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, discarded] using hb

theorem trimmedSize (h : Fin k → Fin (d+1)) (hh : Antitone h) (K : ℕ) :
    ∑ b, (h b).val = (∑ b, (shortCols h K b).val) + discarded h K := by
  unfold discarded
  rw [← boxesByRows, ← boxesByRows, ← boxesByRows, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => trimAdd h hh K i.val)

theorem noLongColumn (h : Fin k → Fin (d+1)) (hh : Antitone h) (K : ℕ)
    (hz : rowAt h K = 0) :
    rowSize (shortCols h K) = rowSize h ∧ discarded h K = 0 := by
  constructor
  · funext i
    exact (shortRow h hh K i.val).trans (by rw [hz, Nat.sub_zero]; rfl)
  · rw [discardedRows h hh, hz]
    simp

theorem pureShape (h : Fin k → Fin (d+1)) (hr : ∀ b, (h b).val ≤ 1) :
    (∀ i : Fin d, rowSize h i = if i.val = 0 then ∑ b, (h b).val else 0) ∧
    ∀ K : ℕ, 1 ≤ K → rowAt h K = 0 := by
  have hz (K : ℕ) (hk : 1 ≤ K) : rowAt h K = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_false_of_mem (fun b _ => not_lt.mpr ((hr b).trans hk))
  refine ⟨?_,hz⟩
  intro i
  split
  next hi =>
    rw [← boxesByRows, Finset.sum_eq_single i]
    · intro j _ hji
      exact hz j.val (Nat.pos_of_ne_zero fun he => hji (Fin.ext (he.trans hi.symm)))
    · simp
  next hi => exact hz i.val (Nat.pos_of_ne_zero hi)

def cutoff (d n : ℕ) := min d ⌈4 * Real.exp 1 * Real.sqrt n⌉₊

theorem cutoffBounds (hd : 0 < d) (hn : 0 < n) : 0 < cutoff d n ∧ cutoff d n ≤ d := by
  unfold cutoff
  exact ⟨lt_min hd (Nat.ceil_pos.mpr (by positivity)), min_le_left _ _⟩

theorem physicalTrimBound {κ : Type} [Fintype κ] (h : Fin k → Fin (d+1)) (hh : Antitone h)
    (e : Slots h ≃ Fin n) (ρ : CMatrix (Fin d)) (hr : ρ.rank ≤ r)
    (B : Matrix (FlagIndices h) κ ℂ) (hb : ∀ j, B.col j ∈ flagSpan h) (m : ℕ)
    (hp : (m : ℂ) * ((B.submatrix (flagEquiv h e) id)ᴴ * tensorPowMatrix ρ n *
      B.submatrix (flagEquiv h e) id).trace ≠ 0) :
    rowCount (shortCols h (cutoff d n)) ≤ min (cutoff d n) r :=
  (trimmedRowBound h hh _).trans (min_le_min le_rfl (physicalRankSupport h e ρ hr B hb m hp))

end
end TrimmedKeyl487
