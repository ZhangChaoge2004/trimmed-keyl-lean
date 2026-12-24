import Papers.TrimmedKeyl487.TableCells

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d n l : ℕ} {a : Diagram d n}

theorem minorRowBound {hl : l ≤ d} {I : Fin l → Fin d} (h : columnMinor hl 1 I ≠ 0) :
    (∀ i, (I i).val < l) ∧ Function.Injective I := by
  constructor
  · intro i
    by_contra! he
    apply h
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have hij : I i ≠ Fin.castLE hl j := fun eq =>
      j.isLt.not_ge ((congrArg Fin.val eq) ▸ he)
    simp only [submatrix_apply,one_apply,ite_eq_right hij]
  · intro i j eq
    by_contra ne
    apply h
    apply Matrix.det_zero_of_row_eq ne
    funext k
    rw [submatrix_apply, submatrix_apply,eq]

def tableVector (t : StandardTableau a) : Word d n → ℂ :=
  wordFlag (heights a) (tableOrder t) 1

theorem tableHighest (t : StandardTableau a) : Highest (rows a) (tableVector t) := by
  rw [← heightsRows a]
  exact wordFlagHighest _ _

theorem tableDiagonal (t : StandardTableau a) : tableVector t t.val = 1 := by
  have he : flagEquiv (heights a) (tableOrder t) t.val =
      fun b => Fin.castLE (Nat.le_of_lt_succ (heights a b).isLt) := by
    funext b j
    exact orderLetter t b j
  change flagAmplitude _ _ (flagEquiv _ _ t.val) = _
  rw [he,flagUnitCoordinate]

theorem tableLeading (t : StandardTableau a) : Leading (tableVector t) t.val := by
  refine ⟨(tableDiagonal t).trans_ne one_ne_zero,?_⟩
  intro x hx
  by_contra! hg
  obtain ⟨p,hp,he⟩ := firstLarger t.val x hg
  obtain ⟨⟨b,i⟩,rfl⟩ := (tableOrder t).surjective p
  rw [orderLetter] at hp
  let I := flagEquiv (heights a) (tableOrder t) x b
  have hdet : columnMinor (Nat.le_of_lt_succ (heights a b).isLt) 1 I ≠ 0 := by
    intro hz
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ b) hz
  obtain ⟨hb,hi⟩ := minorRowBound hdet
  let j : Fin (heights a b).val := ⟨(I i).val,hb i⟩
  have hj : i < j := hp
  have hq := he _ (orderDecreasing t b hj)
  rw [orderLetter] at hq
  exact hj.ne (hi (Fin.ext (congrArg Fin.val hq)))

theorem tableIndependent (a : Diagram d n) :
    LinearIndependent ℂ (tableVector (a := a)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f hf t
  by_contra ht
  let s := Finset.univ.filter (fun u => f u ≠ 0)
  have hs : s.Nonempty := ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image s (fun u => wordNumber n u.val) hs
  have he := congrFun hf v.val
  rw [Finset.sum_apply,Finset.sum_eq_single v] at he
  · simp only [Pi.smul_apply, smul_eq_mul,tableDiagonal,mul_one,Pi.zero_apply] at he
    exact (Finset.mem_filter.mp hv).2 he
  · intro u hu hn
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases hz : f u = 0
    · exact mul_eq_zero_of_left hz _
    apply mul_eq_zero_of_right
    by_contra hp
    have hle := hm u (Finset.mem_filter.mpr ⟨hu,hz⟩)
    exact hn (Subtype.ext (wordNumberInj n (le_antisymm hle ((tableLeading u).2 _ hp))))
  · simp

def tableSeed (t : StandardTableau a) : euclideanPart (highestSpace n (rows a)) :=
  ⟨WithLp.toLp 2 (tableVector t),tableHighest t⟩

def seedCoordinates (a : Diagram d n) :
    euclideanPart (highestSpace n (rows a)) →ₗ[ℂ] (Word d n → ℂ) :=
  (WithLp.linearEquiv 2 ℂ (Word d n → ℂ)).toLinearMap.comp
    (euclideanPart (highestSpace n (rows a))).subtype

theorem tableSeedIndependent (a : Diagram d n) :
    LinearIndependent ℂ (tableSeed (a := a)) :=
  LinearIndependent.of_comp (seedCoordinates a) (tableIndependent a)

theorem multiplicityCount (a : Diagram d n) :
    multiplicity a = Fintype.card (StandardTableau a) :=
  le_antisymm (multiplicityUpper a) (tableSeedIndependent a).fintype_card_le_finrank

theorem standardNonempty (a : Diagram d n) : Nonempty (StandardTableau a) := by
  apply Fintype.card_pos_iff.mp
  rw [← multiplicityCount]
  exact multiplicityPos a

theorem tableSpan (a : Diagram d n) :
    Submodule.span ℂ (Set.range (tableVector (a := a))) = highestSpace n (rows a) := by
  have ht := (tableSeedIndependent a).span_eq_top_of_card_eq_finrank' (multiplicityCount a).symm
  have he := congrArg (Submodule.map (seedCoordinates a)) ht
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_top] at he
  have hr : LinearMap.range (seedCoordinates a) = highestSpace n (rows a) := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    · intro hx
      exact ⟨⟨WithLp.toLp 2 x,hx⟩,rfl⟩
  exact he.trans hr

theorem physicalStandard (a : Diagram d n) (ρ : CMatrix (Fin d)) :
    physicalWeight a ρ = (Fintype.card (StandardTableau a) : ℂ) * (repAction a ρ).trace := by
  rw [physicalWeight,multiplicityCount]

end
end TrimmedKeyl487
