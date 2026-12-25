import Papers.TrimmedKeyl487.Standard

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

/-- 对每个位置逆序删掉该行末格，零起始的列号是后缀中同字母的个数。 -/
def columnAt : (n : ℕ) → Word d n → Fin n → ℕ
  | 0, _, p => p.elim0
  | n+1, w, p => Fin.cases (weight n w.2 w.1) (columnAt n w.2) p

theorem columnAtBound : ∀ n (w : Word d n) (p : Fin n),
    columnAt n w p < weight n w (tensorPowerEquiv n w p)
  | 0, _, p => p.elim0
  | n+1, w, p => by
    cases p using Fin.cases with
    | zero =>
      change weight n w.2 w.1 < (if w.1 = w.1 then 1 else 0) + weight n w.2 w.1
      simp
    | succ p =>
      change columnAt n w.2 p < (if tensorPowerEquiv n w.2 p = w.1 then 1 else 0) +
        weight n w.2 (tensorPowerEquiv n w.2 p)
      exact (columnAtBound n w.2 p).trans_le (Nat.le_add_left _ _)

theorem pathSorted {w : Word d n} (h : StandardPath n w) : Antitone (weight n w) := by
  cases n with
  | zero => intro i j _; exact le_rfl
  | succ n => exact h.1

theorem sameColumnOrder : ∀ {n} {w : Word d n} (_ : StandardPath n w) {p q : Fin n},
    p < q → columnAt n w p = columnAt n w q →
      tensorPowerEquiv n w q < tensorPowerEquiv n w p
  | 0, _, _, p, _, _, _ => p.elim0
  | n+1, w, hs, p, q, hp, he => by
    cases q using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hp).elim
    | succ q =>
      cases p using Fin.cases with
      | zero =>
        change tensorPowerEquiv n w.2 q < w.1
        change weight n w.2 w.1 = columnAt n w.2 q at he
        by_contra! hn
        have ht := pathSorted (w := w.2) hs.2 hn
        rw [he] at ht
        exact (columnAtBound n w.2 q).not_ge ht
      | succ p =>
        exact sameColumnOrder (n := n) (w := w.2) hs.2 (Fin.succ_lt_succ_iff.mp hp) he

variable {a : Diagram d n}

def tableCol (t : StandardTableau a) (p : Fin n) : Fin n :=
  ⟨columnAt n t.val p, (columnAtBound n t.val p).trans_le
    ((Finset.single_le_sum (f := weight n t.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)).trans_eq (weightSum n t.val))⟩

def tableRow (t : StandardTableau a) (p : Fin n) : Fin d := tensorPowerEquiv n t.val p

theorem tableBox (t : StandardTableau a) (p : Fin n) :
    (tableRow t p).val < (heights a (tableCol t p)).val := by
  apply (columnBox (rows a) (rowsAntitone a) _ _).mpr
  rw [← t.property.1]
  exact columnAtBound n t.val p

def tableCell (t : StandardTableau a) (p : Fin n) : Slots (heights a) :=
  ⟨tableCol t p, (⟨(tableRow t p).val,tableBox t p⟩ : Fin _)⟩

theorem tableCellInj (t : StandardTableau a) : Function.Injective (tableCell t) := by
  intro p q h
  have hb : columnAt n t.val p = columnAt n t.val q :=
    congrArg (fun s : Slots (heights a) => s.1.val) h
  have hi : tensorPowerEquiv n t.val p = tensorPowerEquiv n t.val q :=
    Fin.ext (congrArg (fun s : Slots (heights a) => s.2.val) h)
  rcases lt_trichotomy p q with hp | hp | hp
  · exact ((sameColumnOrder t.property.2 hp hb).ne hi.symm).elim
  · exact hp
  · exact ((sameColumnOrder t.property.2 hp hb.symm).ne hi).elim

def tableOrder (t : StandardTableau a) : Slots (heights a) ≃ Fin n :=
  (Equiv.ofBijective (tableCell t) (Fintype.bijective_iff_injective_and_card (tableCell t) |>.mpr
    ⟨tableCellInj t, (Fintype.card_congr (diagramOrder a)).symm⟩)).symm

theorem cellOfOrder (t : StandardTableau a) (s : Slots (heights a)) :
    tableCell t (tableOrder t s) = s := (tableOrder t).symm_apply_apply s

theorem orderOfCell (t : StandardTableau a) (p : Fin n) :
    tableOrder t (tableCell t p) = p := (tableOrder t).apply_symm_apply p

theorem orderLetter (t : StandardTableau a) (b : Fin n) (j : Fin (heights a b).val) :
    tensorPowerEquiv n t.val (tableOrder t ⟨b,j⟩) = Fin.castLE (Nat.le_of_lt_succ (heights a b).isLt) j :=
  Fin.ext (congrArg (fun s : Slots (heights a) => s.2.val) (cellOfOrder t ⟨b,j⟩))

theorem orderDecreasing (t : StandardTableau a) (b : Fin n)
    {i j : Fin (heights a b).val} (h : i < j) :
    tableOrder t ⟨b,j⟩ < tableOrder t ⟨b,i⟩ := by
  by_contra! he
  rcases he.eq_or_lt with eq | lt
  · exact h.ne (eq_of_heq (Sigma.mk.inj_iff.mp ((tableOrder t).injective eq)).2)
  · have hc : columnAt n t.val (tableOrder t ⟨b,i⟩) =
        columnAt n t.val (tableOrder t ⟨b,j⟩) := by
      change (tableCell t _).1.val = (tableCell t _).1.val
      rw [cellOfOrder,cellOfOrder]
    have hn := sameColumnOrder t.property.2 lt hc
    rw [orderLetter,orderLetter] at hn
    exact h.not_ge hn.le

theorem firstLarger : ∀ {n} (x y : Word d n), wordNumber n x < wordNumber n y →
    ∃ p, tensorPowerEquiv n x p < tensorPowerEquiv n y p ∧
      ∀ q, q < p → tensorPowerEquiv n x q = tensorPowerEquiv n y q
  | 0, _, _, h => (Nat.lt_irrefl 0 h).elim
  | n+1, x, y, h => by
    rcases lt_trichotomy x.1 y.1 with hl | he | hg
    · exact ⟨0,hl,fun q hq => (Fin.not_lt_zero q hq).elim⟩
    · change x.1.val * d^n + wordNumber n x.2 < y.1.val * d^n + wordNumber n y.2 at h
      rw [he, Nat.add_lt_add_iff_left] at h
      obtain ⟨p,hp,hq⟩ := firstLarger x.2 y.2 h
      refine ⟨p.succ,hp,?_⟩
      intro q hlt
      cases q using Fin.cases with
      | zero => exact he
      | succ q => exact hq q (Fin.succ_lt_succ_iff.mp hlt)
    · exact ((wordNumberStep y.2 x.2 hg).not_ge h.le).elim

end
end TrimmedKeyl487
