import Papers.TrimmedKeyl487.ColumnTrace

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

theorem orbitImage (a : Diagram d n) {x : Word d n → ℂ}
    (hx : Highest (rows a) x) (W : Matrix (Word d n) (RepIndex a) ℂ)
    (hc : ∀ i, W.col i ∈ orbit x) (hi : Wᴴ * W = 1)
    (ha : ∀ X, tensorPowMatrix X n * W = W * repAction a X) :
    LinearMap.range W.mulVecLin = orbit x := by
  apply orbitIrreducible hx
  · apply unitaryInvariantIff.mpr
    intro X y hy
    obtain ⟨v,rfl⟩ := hy
    refine ⟨repAction a X *ᵥ v,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,ha]
  · rintro _ ⟨v,rfl⟩
    have he : W *ᵥ v = ∑ i, v i • W.col i := by
      funext p
      rw [Finset.sum_apply]
      change ∑ i, W p i * v i = _
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [mulVecLin_apply,he]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hc i))
  · let i : RepIndex a := ⟨0,modelDimPos (heights a)⟩
    let v : RepIndex a → ℂ := Pi.single i 1
    apply (Submodule.ne_bot_iff _).mpr
    refine ⟨W *ᵥ v,⟨v,rfl⟩,?_⟩
    intro hz
    have ht := congrArg (fun u => Wᴴ *ᵥ u) hz
    change Wᴴ *ᵥ W *ᵥ v = Wᴴ *ᵥ 0 at ht
    rw [mulVec_mulVec,hi,one_mulVec,mulVec_zero] at ht
    have h := congrFun ht i
    simp [v] at h

variable (L : Submodule ℂ (Word d n → ℂ))

def subHighest (a : Diagram d n) := L ⊓ highestSpace n (rows a)
def subMultiplicity (a : Diagram d n) := dimPart (subHighest L a)
abbrev SubCopies := Σ a : Diagram d n, Fin (subMultiplicity L a)

def subSeed (a : Diagram d n) (j : Fin (subMultiplicity L a)) :=
  (basisMatrix (subHighest L a)).col j

theorem subSeedMem (a : Diagram d n) (j : Fin (subMultiplicity L a)) :
    subSeed L a j ∈ L ∧ Highest (rows a) (subSeed L a j) :=
  basisCol (subHighest L a) j

theorem subSeedPair (a : Diagram d n) (j k : Fin (subMultiplicity L a)) :
    star (subSeed L a j) ⬝ᵥ subSeed L a k = if j = k then 1 else 0 := by
  have h := congrArg (fun M : CMatrix (Fin (subMultiplicity L a)) => M j k)
    (basisIso (subHighest L a))
  exact h.trans Matrix.one_apply

theorem subSeedNotZero (a : Diagram d n) (j : Fin (subMultiplicity L a)) :
    subSeed L a j ≠ 0 := by
  intro he
  have h := subSeedPair L a j j
  rw [he,dotProduct_zero,ite_eq_left rfl] at h
  exact zero_ne_one h

theorem subSeedOrthogonal {a b : Diagram d n} {j : Fin (subMultiplicity L a)}
    {k : Fin (subMultiplicity L b)} (h : (⟨a,j⟩ : SubCopies L) ≠ ⟨b,k⟩) :
    star (subSeed L a j) ⬝ᵥ subSeed L b k = 0 := by
  by_cases e : a = b
  · subst b
    rw [subSeedPair,ite_eq_right (show j ≠ k from fun e => h (by rw [e]))]
  · exact differentWeights (subSeedMem L a j).2.1 (subSeedMem L b k).2.1
      (fun he => e (rowsInjective he))

def subEmbedding (a : Diagram d n) (j : Fin (subMultiplicity L a)) :=
  (sameWeightEmbedding a (subSeedMem L a j).2 (subSeedNotZero L a j)).choose

theorem subCol (a : Diagram d n) (j : Fin (subMultiplicity L a)) (i : RepIndex a) :
    (subEmbedding L a j).col i ∈ orbit (subSeed L a j) :=
  (sameWeightEmbedding a (subSeedMem L a j).2 (subSeedNotZero L a j)).choose_spec.1 i

theorem subIso (a : Diagram d n) (j : Fin (subMultiplicity L a)) :
    (subEmbedding L a j)ᴴ * subEmbedding L a j = 1 :=
  (sameWeightEmbedding a (subSeedMem L a j).2 (subSeedNotZero L a j)).choose_spec.2.1

theorem subAction (a : Diagram d n) (j : Fin (subMultiplicity L a)) (X : CMatrix (Fin d)) :
    tensorPowMatrix X n * subEmbedding L a j = subEmbedding L a j * repAction a X :=
  (sameWeightEmbedding a (subSeedMem L a j).2 (subSeedNotZero L a j)).choose_spec.2.2 X

theorem subAdjoint (a : Diagram d n) (j : Fin (subMultiplicity L a)) (X : CMatrix (Fin d)) :
    (subEmbedding L a j)ᴴ * tensorPowMatrix X n = repAction a X * (subEmbedding L a j)ᴴ := by
  have h := congrArg Matrix.conjTranspose (subAction L a j Xᴴ)
  unfold repAction at *
  rw [conjTranspose_mul,copiesStar,conjTranspose_conjTranspose,conjTranspose_mul,modelStar,
    conjTranspose_conjTranspose] at h
  exact h

theorem subImage (a : Diagram d n) (j : Fin (subMultiplicity L a)) :
    LinearMap.range (subEmbedding L a j).mulVecLin = orbit (subSeed L a j) :=
  orbitImage a (subSeedMem L a j).2 _ (subCol L a j) (subIso L a j) (subAction L a j)

theorem subOrthogonal {a b : Diagram d n} {j : Fin (subMultiplicity L a)}
    {k : Fin (subMultiplicity L b)} (h : (⟨a,j⟩ : SubCopies L) ≠ ⟨b,k⟩) :
    (subEmbedding L a j)ᴴ * subEmbedding L b k = 0 := by
  ext p q
  exact orbitOrthogonal (subSeedMem L b k).2 (subSeedMem L a j).2 (subSeedOrthogonal L h)
    (subCol L b k q) (subCol L a j p)

theorem subRange (hi : TensorInvariant L) (a : Diagram d n) (j : Fin (subMultiplicity L a)) :
    LinearMap.range (subEmbedding L a j).mulVecLin ≤ L := by
  rw [subImage]
  exact orbitMinimal hi (subSeedMem L a j).1

end
end TrimmedKeyl487
