import Papers.TrimmedKeyl487.ColumnDelete

open QIT QIT.TensorPower
namespace TrimmedKeyl487
noncomputable section
variable {d n h : ℕ}

theorem standardSorted {w : Word d n} (hw : StandardPath n w) : Antitone (weight n w) := by
  cases n with
  | zero => exact antitone_const
  | succ n => exact hw.1

theorem erasedHeadLe (x y : Word d (n+1)) (hx : StandardPath (n+1) x)
    (he : weight (n+1) x = weight (n+1) y) (hz : weight n x.2 x.1 = 0) :
    y.1 ≤ x.1 := by
  by_contra! hl
  have hv := standardSorted hx.2 hl.le
  have hw := congrFun he y.1
  have he' : weight n x.2 y.1 = 0 := Nat.eq_zero_of_le_zero (hv.trans hz.le)
  simp [weight,hl.ne',he'] at hw
  omega

theorem recoverRows : ∀ n (x y : Word d n), StandardPath n x → StandardPath n y →
    weight n x = weight n y → firstMask n x = firstMask n y → remainingRows n x = remainingRows n y →
    x = y
  | 0, x, y, _, _, _, _, _ => by cases x; cases y; rfl
  | n+1, x, y, hx, hy, he, hm, hr => by
    have hm' : firstMask n x.2 = firstMask n y.2 := by rw [← maskPrior x,hm,maskPrior]
    have hk : weight n x.2 x.1 = 0 ↔ weight n y.2 y.1 = 0 := by rw [← maskLast,← maskLast,hm]
    have hc : x.1 = y.1 ∧ remainingRows n x.2 = remainingRows n y.2 := by
      by_cases hz : weight n x.2 x.1 = 0
      · rw [remainingRows,remainingRows,ite_eq_left hz,ite_eq_left (hk.mp hz)] at hr
        exact ⟨le_antisymm (erasedHeadLe y x hy he.symm (hk.mp hz)) (erasedHeadLe x y hx he hz),hr⟩
      · rw [remainingRows,remainingRows,ite_eq_right hz,ite_eq_right (mt hk.mpr hz)] at hr
        exact List.cons.inj hr
    have hw : weight n x.2 = weight n y.2 := by
      funext i
      have hq := congrFun he i
      simp only [weight,hc.1] at hq
      omega
    exact Prod.ext hc.1 (recoverRows n _ _ hx.2 hy.2 hw hm' hc.2)

theorem remainingTable (a : Diagram d n) (hh : columnHeight (rows a) = h) (t : StandardTableau a) :
    ∃ u : StandardTableau (deleteColumn a hh), rowList (n-h) u.val = remainingRows n t.val := by
  obtain ⟨_,k,v,hl,hv,hp⟩ := columnWord n t.val t.property.2
  rw [t.property.1] at hv
  have hn := columnSize (rows a)
  rw [← hv,weightSum,hh,rowsSize] at hn
  have hk : k = n-h := by omega
  subst k
  exact ⟨⟨v,hv,hp⟩,hl⟩

theorem multiplicityDelete (a : Diagram d n) (hh : columnHeight (rows a) = h) :
    multiplicity a ≤ n.choose h * multiplicity (deleteColumn a hh) := by
  classical
  let s := (Finset.range n).powersetCard h
  let f : StandardTableau a → s × StandardTableau (deleteColumn a hh) := fun t =>
    (⟨firstMask n t.val,Finset.mem_powersetCard.mpr ⟨firstMaskRange n t.val,by
      rw [(columnWord n t.val t.property.2).1,t.property.1,hh]⟩⟩,(remainingTable a hh t).choose)
  have hfi : Function.Injective f := by
    intro x y he
    have hm : firstMask n x.val = firstMask n y.val := congrArg (fun z => z.1.val) he
    have hr : remainingRows n x.val = remainingRows n y.val := by
      rw [← (remainingTable a hh x).choose_spec,← (remainingTable a hh y).choose_spec]
      exact congrArg (fun z => rowList (n-h) z.2.val) he
    exact Subtype.ext (recoverRows n _ _ x.property.2 y.property.2
      (x.property.1.trans y.property.1.symm) hm hr)
  rw [multiplicityCount,multiplicityCount]
  simpa only [s,Fintype.card_prod,Fintype.card_coe,Finset.card_powersetCard,Finset.card_range]
    using Fintype.card_le_of_injective f hfi

end
end TrimmedKeyl487
