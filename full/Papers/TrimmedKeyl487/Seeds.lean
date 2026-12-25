import Papers.TrimmedKeyl487.FlagHighest
import Papers.TrimmedKeyl487.Transport

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {d n k : ℕ}

def Diagram (d n : ℕ) := {lam : Fin d → ℕ // Antitone lam ∧ ∑ i, lam i = n}

def rows (a : Diagram d n) : Fin d → ℕ := a.val

theorem rowsAntitone (a : Diagram d n) : Antitone (rows a) := a.property.1
theorem rowsSize (a : Diagram d n) : ∑ i, rows a i = n := a.property.2

theorem rowsInjective : Function.Injective (rows (d := d) (n := n)) := by
  intro a b h
  exact Subtype.ext h

def boundedRows (a : Diagram d n) (i : Fin d) : Fin (n+1) :=
  ⟨rows a i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := rows a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (rowsSize a))⟩

instance : Fintype (Diagram d n) :=
  Fintype.ofInjective boundedRows (fun _ _ h =>
    rowsInjective (funext fun i => congrArg Fin.val (congrFun h i)))

instance : DecidableEq (Diagram d n) := Classical.decEq _

def heights (a : Diagram d n) := columns n (rows a)

theorem heightsSorted (a : Diagram d n) : Antitone (heights a) := columnsAntitone _ _

theorem heightsSum (a : Diagram d n) : ∑ b, (heights a b).val = n :=
  columnsSize _ (rowsAntitone a) (rowsSize a)

theorem heightsRows (a : Diagram d n) : rowSize (heights a) = rows a :=
  rowRecover _ (rowsAntitone a) (rowsSize a)

def diagramOrder (a : Diagram d n) := slotOrder (heights a) (heightsSum a)

def initialFlag (a : Diagram d n) : Word d n → ℂ :=
  wordFlag (heights a) (diagramOrder a) 1

theorem initialHighest (a : Diagram d n) : Highest (rows a) (initialFlag a) := by
  have h := wordFlagHighest (heights a) (diagramOrder a)
  rw [heightsRows] at h
  exact h

theorem initialNotZero (a : Diagram d n) : initialFlag a ≠ 0 :=
  wordFlagNonzero _ _

def multiplicity (a : Diagram d n) := dimPart (highestSpace n (rows a))

theorem multiplicityPos (a : Diagram d n) : 0 < multiplicity a :=
  dimPartPos (highestSpace n (rows a)) (initialHighest a) (initialNotZero a)

def seed (a : Diagram d n) (j : Fin (multiplicity a)) : Word d n → ℂ :=
  (basisMatrix (highestSpace n (rows a))).col j

theorem seedHighest (a : Diagram d n) (j : Fin (multiplicity a)) :
    Highest (rows a) (seed a j) := basisCol (highestSpace n (rows a)) j

theorem seedPair (a : Diagram d n) (j l : Fin (multiplicity a)) :
    star (seed a j) ⬝ᵥ seed a l = if j = l then 1 else 0 := by
  have h := congrArg (fun M : CMatrix (Fin (multiplicity a)) => M j l)
    (basisIso (highestSpace n (rows a)))
  exact h.trans Matrix.one_apply

theorem seedLength (a : Diagram d n) (j : Fin (multiplicity a)) :
    star (seed a j) ⬝ᵥ seed a j = 1 := by rw [seedPair,ite_eq_left rfl]

theorem seedNonzero (a : Diagram d n) (j : Fin (multiplicity a)) : seed a j ≠ 0 := by
  intro he
  have h := seedLength a j
  rw [he,dotProduct_zero] at h
  exact zero_ne_one h

theorem seedOrthogonal {a b : Diagram d n} {j : Fin (multiplicity a)} {l : Fin (multiplicity b)}
    (h : (⟨a,j⟩ : Σ a : Diagram d n, Fin (multiplicity a)) ≠ ⟨b,l⟩) :
    star (seed a j) ⬝ᵥ seed b l = 0 := by
  by_cases e : a = b
  · subst b
    rw [seedPair,ite_eq_right (show j ≠ l from fun e => h (by rw [e]))]
  · exact differentWeights (seedHighest _ _).1 (seedHighest _ _).1 (fun he => e (rowsInjective he))

theorem modelColumnOrbit (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n) (j : ModelIndex h) :
    (modelEmbedding h e).col j ∈ orbit (wordFlag h e 1) := by
  have hb := basisCol (flagSpan h) j
  suffices ∀ v ∈ flagSpan h, v ∘ (flagEquiv h e) ∈ orbit (wordFlag h e 1) from this _ hb
  intro v hv
  unfold flagSpan at hv
  induction hv using Submodule.span_induction with
  | mem v he =>
    obtain ⟨U,rfl⟩ := he
    have hm := orbitVector (wordFlag h e 1) U
    rw [wordFlagAction,Matrix.mul_one] at hm
    exact hm
  | zero => exact Submodule.zero_mem _
  | add v w _ _ hv hw => exact Submodule.add_mem _ hv hw
  | smul c v _ hv => exact Submodule.smul_mem _ _ hv

abbrev RepIndex (a : Diagram d n) := ModelIndex (heights a)
def repAction (a : Diagram d n) := modelAction (heights a)

theorem seedEmbeddingExists (a : Diagram d n) (j : Fin (multiplicity a)) :
    ∃ W : Matrix (Word d n) (RepIndex a) ℂ, (∀ i, W.col i ∈ orbit (seed a j)) ∧
      Wᴴ * W = 1 ∧ ∀ X, tensorPowMatrix X n * W = W * repAction a X := by
  let y := magnitude (initialFlag a) • seed a j
  have hy : Highest (rows a) y := (highestSpace n (rows a)).smul_mem _ (seedHighest a j)
  have h := transferEmbedding (initialHighest a) hy (matchLength _ _ (seedLength a j))
    (modelEmbedding (heights a) (diagramOrder a)) (repAction a) (modelColumnOrbit _ _)
    (modelIso _ _) (modelIntertwine _ _)
  unfold y at h
  rw [orbitScale _ _ (magnitudeNonzero (initialNotZero a))] at h
  exact h

def seedEmbedding (a : Diagram d n) (j : Fin (multiplicity a)) :=
  (seedEmbeddingExists a j).choose

theorem seedEmbeddingCol (a : Diagram d n) (j : Fin (multiplicity a)) (i : RepIndex a) :
    (seedEmbedding a j).col i ∈ orbit (seed a j) := (seedEmbeddingExists a j).choose_spec.1 i

theorem seedEmbeddingIso (a : Diagram d n) (j : Fin (multiplicity a)) :
    (seedEmbedding a j)ᴴ * seedEmbedding a j = 1 := (seedEmbeddingExists a j).choose_spec.2.1

theorem seedEmbeddingAction (a : Diagram d n) (j : Fin (multiplicity a)) (X : CMatrix (Fin d)) :
    tensorPowMatrix X n * seedEmbedding a j = seedEmbedding a j * repAction a X :=
  (seedEmbeddingExists a j).choose_spec.2.2 X

theorem seedEmbeddingOrthogonal {a b : Diagram d n} {j : Fin (multiplicity a)}
    {l : Fin (multiplicity b)}
    (h : (⟨a,j⟩ : Σ a : Diagram d n, Fin (multiplicity a)) ≠ ⟨b,l⟩) :
    (seedEmbedding a j)ᴴ * seedEmbedding b l = 0 := by
  ext p q
  exact orbitOrthogonal (seedHighest b l) (seedHighest a j) (seedOrthogonal h)
    (seedEmbeddingCol _ _ q) (seedEmbeddingCol _ _ p)

end
end TrimmedKeyl487
