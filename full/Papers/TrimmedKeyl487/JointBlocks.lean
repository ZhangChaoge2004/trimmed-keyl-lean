import Papers.TrimmedKeyl487.Joint

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

theorem jointCol (a : Diagram d n) (j : Fin (multiplicity a)) (i : RepIndex a) :
    (jointEmbedding a j).col i ∈ orbit (seed a j) := by
  have hm : (jointEmbedding a j).col i ∈ orbit (scaledSeed a j) :=
    orbitCharacterization.mpr ⟨commonMatrix a i,(commonExists a).choose_spec.1 i,rfl⟩
  rw [scaledSeed,orbitScale _ _ (magnitudeNonzero (initialNotZero a))] at hm
  exact hm

theorem jointContained (a : Diagram d n) (j : Fin (multiplicity a)) :
    seedEmbedding a j * (seedEmbedding a j)ᴴ * jointEmbedding a j = jointEmbedding a j := by
  ext w i
  have hm := jointCol a j i
  rw [← seedImage] at hm
  obtain ⟨v,hv⟩ := hm
  rw [mulVecLin_apply] at hv
  have he : (seedEmbedding a j * (seedEmbedding a j)ᴴ) *ᵥ (jointEmbedding a j).col i =
      (jointEmbedding a j).col i := by
    rw [← hv,mulVec_mulVec,Matrix.mul_assoc,seedEmbeddingIso,Matrix.mul_one]
  exact congrFun he w

theorem jointProjection (a : Diagram d n) (j : Fin (multiplicity a)) :
    jointEmbedding a j * (jointEmbedding a j)ᴴ = seedEmbedding a j * (seedEmbedding a j)ᴴ := by
  let V := jointEmbedding a j
  let W := seedEmbedding a j
  have hi : W * Wᴴ * V = V := jointContained a j
  have he : (Vᴴ * W) * (Wᴴ * V) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc W,hi]
    exact jointIso a j
  have hr := _root_.mul_eq_one_comm.mp he
  have ht : V * Vᴴ * W = W := by
    calc
      _ = W * ((Wᴴ * V) * (Vᴴ * W)) := by
        rw [← Matrix.mul_assoc W,← Matrix.mul_assoc W Wᴴ,hi, Matrix.mul_assoc]
      _ = _ := by rw [hr,Matrix.mul_one]
  have hh := congrArg Matrix.conjTranspose hi
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose] at hh
  change V * Vᴴ = W * Wᴴ
  calc
    _ = V * (Vᴴ * (W * Wᴴ)) := by rw [hh]
    _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ht]

def jointBlocks (d n : ℕ) :
    CopyBlocks (Fin d) (Diagram d n) RepIndex multiplicity n where
  W := jointEmbedding
  act := repAction
  iso := jointIso
  complete := by
    simp_rw [jointProjection]
    exact (physicalBlocks d n).complete
  intertwine X a j := jointTensor a j X

theorem jointLabel (a : Diagram d n) :
    labelProjection (jointBlocks d n) a = labelProjection (physicalBlocks d n) a :=
  Finset.sum_congr rfl fun j _ => jointProjection a j

theorem jointState (a : Diagram d n) (ρ : CMatrix (Fin d)) :
    blockState (jointBlocks d n) a ρ = multiplicity a • repAction a ρ :=
  blockMultiplicity _ _ _

theorem jointProbability (a : Diagram d n) (ρ : CMatrix (Fin d)) :
    (blockState (jointBlocks d n) a ρ).trace = physicalWeight a ρ := by
  rw [jointState,← physicalState,physicalMass]

theorem jointOffDiagonal {a b : Diagram d n} {j : Fin (multiplicity a)}
    {k : Fin (multiplicity b)} (h : (⟨a,j⟩ : CopiesIndex d n) ≠ ⟨b,k⟩) :
    (jointEmbedding a j)ᴴ * jointEmbedding b k = 0 :=
  embeddingOrthogonal (jointBlocks d n) h

theorem jointPermutationBlock (a : Diagram d n) (j k : Fin (multiplicity a))
    (σ : Equiv.Perm (Fin n)) :
    (jointEmbedding a k)ᴴ * placeAction d σ * jointEmbedding a j =
      spechtAction a σ k j • (1 : CMatrix (RepIndex a)) := by
  rw [Matrix.mul_assoc,jointPermutation,Matrix.mul_sum,Finset.sum_eq_single k]
  · rw [Matrix.mul_smul,jointIso]
  · intro i _ hi
    have h : (⟨a,k⟩ : CopiesIndex d n) ≠ ⟨a,i⟩ :=
      fun eq => hi (eq_of_heq (Sigma.mk.inj_iff.mp eq).2.symm)
    rw [Matrix.mul_smul,jointOffDiagonal h,smul_zero]
  · simp

theorem jointPermutationOff {a b : Diagram d n} (h : a ≠ b) (j : Fin (multiplicity a))
    (k : Fin (multiplicity b)) (σ : Equiv.Perm (Fin n)) :
    (jointEmbedding a j)ᴴ * placeAction d σ * jointEmbedding b k = 0 := by
  rw [Matrix.mul_assoc,jointPermutation,Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : (⟨a,j⟩ : CopiesIndex d n) ≠ ⟨b,i⟩ := fun eq => h (congrArg Sigma.fst eq)
  rw [Matrix.mul_smul,jointOffDiagonal hi,smul_zero]

end
end TrimmedKeyl487
