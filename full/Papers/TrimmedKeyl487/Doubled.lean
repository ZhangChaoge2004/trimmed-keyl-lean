import Papers.TrimmedKeyl487.SquareWeights

open QIT QIT.TensorPower Matrix
open scoped Kronecker ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def doubleDiagram (a : Diagram d n) : Diagram d (n+n) :=
  ⟨rows a + rows a,fun _ _ hij => Nat.add_le_add (rowsAntitone a hij) (rowsAntitone a hij),
    by simp only [Pi.add_apply,Finset.sum_add_distrib,rowsSize]⟩

theorem doubleRows (a : Diagram d n) (i : Fin d) :
    rows (doubleDiagram a) i = 2 * rows a i := (two_mul _).symm

theorem doublePrefix (a : Diagram d n) (k : ℕ) :
    weightPrefix k (rows (doubleDiagram a)) = 2 * weightPrefix k (rows a) := by
  simp only [weightPrefix,doubleRows,Finset.mul_sum]

def pairedWord (x : Word d n → ℂ) := pairVector x x ∘ wordPair d n n

theorem pairedWordNonzero {x : Word d n → ℂ} (hne : x ≠ 0) : pairedWord x ≠ 0 := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hne
  intro hz
  have h := congrFun hz ((wordPair d n n).symm (u,u))
  simp only [pairedWord,Function.comp_apply,Equiv.apply_symm_apply,pairVector,Pi.zero_apply] at h
  exact mul_ne_zero hu hu h

theorem pairedWordAction (X : CMatrix (Fin d)) (x : Word d n → ℂ) :
    tensorPowMatrix X (n+n) *ᵥ pairedWord x = pairedWord (tensorPowMatrix X n *ᵥ x) := by
  have he : pairedWord x ∘ (wordPair d n n).symm = pairVector x x := by
    funext i
    simp [pairedWord]
  rw [wordPairCopies X n n,submatrix_mulVec_equiv,he,pairAction]
  rfl

theorem pairedWordGen (X : CMatrix (Fin d)) (x : Word d n → ℂ) (w : Word d (n+n)) :
    (copyGenerator X (n+n) *ᵥ pairedWord x) w =
      (copyGenerator X n *ᵥ x) (wordPair d n n w).1 * x (wordPair d n n w).2 +
      x (wordPair d n n w).1 * (copyGenerator X n *ᵥ x) (wordPair d n n w).2 := by
  have ht := tensorActionDeriv X (pairedWord x) w
  simp_rw [pairedWordAction] at ht
  have hp := (tensorActionDeriv X x (wordPair d n n w).1).mul
    (tensorActionDeriv X x (wordPair d n n w).2)
  simp only [zero_smul,add_zero,tensorPowMatrix_one,one_mulVec] at hp
  exact ht.unique hp

theorem pairedHighest {lam : Fin d → ℕ} {x : Word d n → ℂ} (hx : Highest lam x) :
    Highest (lam + lam) (pairedWord x) := by
  constructor
  · intro i
    funext w
    have he := pairedWordGen (single i i 1) x w
    change (genUnit (n+n) i i *ᵥ pairedWord x) w =
      (genUnit n i i *ᵥ x) _ * _ + _ * (genUnit n i i *ᵥ x) _ at he
    rw [he,hx.1]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Nat.cast_add,pairedWord,
      Function.comp_apply,pairVector]
    ring
  · intro i j hij
    funext w
    have he := pairedWordGen (single i j 1) x w
    change (genUnit (n+n) i j *ᵥ pairedWord x) w =
      (genUnit n i j *ᵥ x) _ * _ + _ * (genUnit n i j *ᵥ x) _ at he
    rw [he,hx.2 i j hij]
    simp

theorem pairedMem (a : Diagram d n) {x : Word d n → ℂ} (hx : x ∈ orbit (initialFlag a)) :
    pairedWord x ∈ squareSpace a := by
  rw [← directImage] at hx
  obtain ⟨v,hv⟩ := hx
  rw [mulVecLin_apply] at hv
  refine ⟨pairVector v v,?_⟩
  rw [mulVecLin_apply,squareEmbedding,← hv]
  have h := pairAction (directEmbedding a) (directEmbedding a) v v
  exact congrArg (fun y => y ∘ wordPair d n n) h

theorem doubleAppears (a : Diagram d n) :
    0 < subMultiplicity (squareSpace a) (doubleDiagram a) :=
  dimPartPos (subHighest (squareSpace a) (doubleDiagram a))
    (show pairedWord (initialFlag a) ∈ subHighest (squareSpace a) (doubleDiagram a) from
      ⟨pairedMem a (orbitSelf _),pairedHighest (initialHighest a)⟩)
    (pairedWordNonzero (initialNotZero a))

theorem doubleBound (a : Diagram d n) (b : ℕ) :
    dimFraction b (doubleDiagram a) ≤ squareMax a b :=
  squareMaxBound a b _ (doubleAppears a)

end
end TrimmedKeyl487
