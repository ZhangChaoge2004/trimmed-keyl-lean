import Papers.TrimmedKeyl487.Rectangular

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n b : ℕ}

abbrev shapeGrid (a : Diagram d n) (p : Fin n) := (heights a p).val

theorem gridFits (a : Diagram d n) : ∀ p, shapeGrid a p ≤ d :=
  fun p => Nat.le_of_lt_succ (heights a p).isLt

theorem columnWithinRows (a : Diagram d n) (p : Fin n) :
    shapeGrid a p ≤ rowCount (heights a) := by
  have he : shapeGrid a p ≤ d := gridFits a p
  have hi : (Finset.univ.filter (fun i : Fin d => i.val < shapeGrid a p)).card =
      shapeGrid a p := by rw [Fin.card_filter_val_lt,min_eq_right he]
  rw [← hi]
  apply Finset.card_le_card
  intro i h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.card_pos.mpr ?_⟩
  exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩⟩

theorem gridFitsIff (a : Diagram d n) (b : ℕ) :
    (∀ p, shapeGrid a p ≤ b) ↔ rowCount (heights a) ≤ b :=
  ⟨rowCountBound _,fun h p => (columnWithinRows a p).trans h⟩

def sectorDim (a : Diagram d n) (b : ℕ) :=
  if hb : ∀ p, shapeGrid a p ≤ b then Fintype.card (GridModel hb) else 0

theorem sectorDimFull (a : Diagram d n) : sectorDim a d = Fintype.card (RepIndex a) := by
  rw [sectorDim,dite_eq_left (gridFits a)]

theorem sectorDimPositive (a : Diagram d n) (b : ℕ) :
    0 < sectorDim a b ↔ rowCount (heights a) ≤ b := by
  rw [← gridFitsIff,sectorDim]
  split
  next hb =>
    exact iff_of_true (Fintype.card_pos_iff.mpr ⟨⟨0,modelDimPos (fitHeight _ hb)⟩⟩) hb
  next hb => exact iff_of_false (Nat.lt_irrefl _) hb

def projectedShape (a : Diagram d n) (hb : ∀ p, shapeGrid a p ≤ b) : Diagram b n :=
  ⟨rowSize (fitHeight _ hb),rowSizeAntitone _,(boxesByRows _).trans (heightsSum a)⟩

theorem projectedHeight (a : Diagram d n) (hb : ∀ p, shapeGrid a p ≤ b) :
    heights (projectedShape a hb) = fitHeight _ hb :=
  columnRecover _ (fun _ _ hp => heightsSorted a hp)

theorem projectedDim (a : Diagram d n) (hb : ∀ p, shapeGrid a p ≤ b) :
    sectorDim a b = Fintype.card (RepIndex (projectedShape a hb)) := by
  rw [sectorDim,dite_eq_left hb]
  unfold RepIndex
  rw [projectedHeight]

theorem sectorMissing (a : Diagram d n) (hb : ¬∀ p, shapeGrid a p ≤ b)
    {X : CMatrix (Fin d)} (hr : X.rank ≤ b) : repAction a X = 0 := by
  push Not at hb
  obtain ⟨p,hp⟩ := hb
  exact tallCompressionZero (heights a) X p (hr.trans_lt hp) _ (basisCol _)

theorem sectorTrace (a : Diagram d n) {J : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) :
    (repAction a (J * Jᴴ)).trace = (sectorDim a b : ℂ) := by
  unfold sectorDim
  split
  next hb => exact rectTrace (gridFits a) hb hj
  next hb =>
    have hr : (J * Jᴴ).rank ≤ b := (rank_mul_le_left _ _).trans (rank_le_width J)
    rw [sectorMissing a hb hr,trace_zero,Nat.cast_zero]

theorem sectorProjector (a : Diagram d n) {J : Matrix (Fin d) (Fin b) ℂ}
    (hj : Jᴴ * J = 1) :
    (repAction a (J * Jᴴ)).IsHermitian ∧
    repAction a (J * Jᴴ) * repAction a (J * Jᴴ) = repAction a (J * Jᴴ) := by
  refine ⟨(physicalPositive a (Matrix.posSemidef_self_mul_conjTranspose J)).isHermitian,?_⟩
  unfold repAction
  rw [← modelMul,← Matrix.mul_assoc,Matrix.mul_assoc J Jᴴ J,hj,Matrix.mul_one]

theorem sectorSupported (a : Diagram d n) {J : Matrix (Fin d) (Fin b) ℂ}
    (hj : Jᴴ * J = 1) :
    repAction a (J * Jᴴ) ≠ 0 ↔ rowCount (heights a) ≤ b := by
  have hp := physicalPositive a (Matrix.posSemidef_self_mul_conjTranspose J)
  rw [← hp.trace_eq_zero_iff.ne,sectorTrace a hj,← sectorDimPositive,Nat.cast_ne_zero]
  exact Nat.pos_iff_ne_zero.symm

theorem gridIrreducible {h : Fin n → Fin (d+1)} (hs : Antitone h) (hn : ∑ p, (h p).val = n)
    (L : Submodule ℂ (ModelIndex h → ℂ))
    (hi : ∀ (U : CMatrix (Fin d)), U ∈ unitary _ → ∀ x ∈ L, modelAction h U *ᵥ x ∈ L)
    (hl : L ≠ ⊥) : L = ⊤ := by
  let a : Diagram d n := ⟨rowSize h,rowSizeAntitone _,(boxesByRows _).trans hn⟩
  have he : heights a = h := columnRecover h hs
  have ht : ∀ S : Submodule ℂ (ModelIndex (heights a) → ℂ),
      (∀ (U : CMatrix (Fin d)), U ∈ unitary _ → ∀ x ∈ S, modelAction (heights a) U *ᵥ x ∈ S) →
      S ≠ ⊥ → S = ⊤ := repIrreducible a
  rw [he] at ht
  exact ht L hi hl

end
end TrimmedKeyl487
