import Papers.TrimmedKeyl487.Specht

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

def spechtBasis (a : Diagram d n) : Matrix (Word d n) (Fin (multiplicity a)) ℂ :=
  basisMatrix (highestSpace n (rows a))

def spechtAction (a : Diagram d n) (σ : Equiv.Perm (Fin n)) : CMatrix (Fin (multiplicity a)) :=
  (spechtBasis a)ᴴ * placeAction d σ * spechtBasis a

theorem spechtBasisIso (a : Diagram d n) :
    (spechtBasis a)ᴴ * spechtBasis a = 1 := basisIso _

theorem spechtBasisRange (a : Diagram d n) :
    LinearMap.range (spechtBasis a).mulVecLin = specht a := by
  rw [spechtHighest]
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact basisRange _ v
  · intro hx
    refine ⟨(spechtBasis a)ᴴ *ᵥ x,?_⟩
    rw [mulVecLin_apply,mulVec_mulVec]
    exact basisResolves _ hx

theorem spechtIntertwine (a : Diagram d n) (σ : Equiv.Perm (Fin n)) :
    placeAction d σ * spechtBasis a = spechtBasis a * spechtAction a σ := by
  apply basisIntertwine
  rw [← spechtHighest a]
  exact fun _ hx => spechtInvariant a σ hx

theorem spechtOne (a : Diagram d n) : spechtAction a 1 = 1 := by
  rw [spechtAction,placeOne,Matrix.mul_one,spechtBasisIso]

theorem spechtMul (a : Diagram d n) (σ τ : Equiv.Perm (Fin n)) :
    spechtAction a (σ * τ) = spechtAction a σ * spechtAction a τ := by
  rw [spechtAction,placeMul,Matrix.mul_assoc,Matrix.mul_assoc,spechtIntertwine a τ,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]
  rfl

theorem spechtUnitary (a : Diagram d n) (σ : Equiv.Perm (Fin n)) :
    (spechtAction a σ)ᴴ * spechtAction a σ = 1 := by
  have h := congrArg (fun X : Matrix (Word d n) (Fin (multiplicity a)) ℂ => Xᴴ * X)
    (spechtIntertwine a σ)
  rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc
    (placeAction d σ)ᴴ,placeUnitary,Matrix.one_mul,spechtBasisIso,Matrix.mul_assoc,
    ← Matrix.mul_assoc (spechtBasis a)ᴴ,spechtBasisIso,Matrix.one_mul] at h
  exact h.symm

theorem placeSeed (a : Diagram d n) (σ : Equiv.Perm (Fin n)) (j : Fin (multiplicity a)) :
    placeAction d σ *ᵥ seed a j = ∑ k, spechtAction a σ k j • seed a k := by
  funext w
  have he := congrArg (fun X : Matrix (Word d n) (Fin (multiplicity a)) ℂ => X w j)
    (spechtIntertwine a σ)
  rw [Finset.sum_apply]
  refine he.trans ?_
  change (∑ k, spechtBasis a w k * spechtAction a σ k j) = _
  exact Finset.sum_congr rfl fun k _ => mul_comm (spechtBasis a w k) (spechtAction a σ k j)

theorem orbitCommuting {x y : Word d n → ℂ} (hy : y ∈ orbit x) :
    ∃ F ∈ envelope d n, (∀ σ, Commute (placeAction d σ) F) ∧ F *ᵥ x = y := by
  unfold orbit at hy
  induction hy using Submodule.span_induction with
  | mem y he =>
    obtain ⟨X,rfl⟩ := he
    exact ⟨_,tensorMem X n,fun σ => permutationCopies X n σ⁻¹,rfl⟩
  | zero => exact ⟨0,(envelope d n).zero_mem,fun _ => Commute.zero_right _,zero_mulVec x⟩
  | add a b _ _ ha hb =>
    obtain ⟨A,hA,hc,rfl⟩ := ha
    obtain ⟨B,hB,hd,rfl⟩ := hb
    exact ⟨A+B,Submodule.add_mem _ hA hB,fun σ => (hc σ).add_right (hd σ),add_mulVec A B x⟩
  | smul c a _ ha =>
    obtain ⟨A,hA,hc,rfl⟩ := ha
    exact ⟨c • A,Submodule.smul_mem _ _ hA,fun σ => (hc σ).smul_right c,smul_mulVec c A x⟩

theorem commonExists (a : Diagram d n) :
    ∃ F : RepIndex a → CMatrix (Word d n), (∀ i, F i ∈ envelope d n) ∧
      (∀ i σ, Commute (placeAction d σ) (F i)) ∧
      matrixOrbit F (initialFlag a) = modelEmbedding (heights a) (diagramOrder a) := by
  choose F hf hc he using
    fun i => orbitCommuting (modelColumnOrbit (heights a) (diagramOrder a) i)
  refine ⟨F,hf,hc,?_⟩
  ext w i
  exact congrFun (he i) w

def commonMatrix (a : Diagram d n) := (commonExists a).choose

def scaledSeed (a : Diagram d n) (j : Fin (multiplicity a)) :=
  magnitude (initialFlag a) • seed a j

theorem scaledHighest (a : Diagram d n) (j : Fin (multiplicity a)) :
    Highest (rows a) (scaledSeed a j) :=
  (highestSpace n (rows a)).smul_mem _ (seedHighest a j)

def jointEmbedding (a : Diagram d n) (j : Fin (multiplicity a)) :=
  matrixOrbit (commonMatrix a) (scaledSeed a j)

theorem jointIso (a : Diagram d n) (j : Fin (multiplicity a)) :
    (jointEmbedding a j)ᴴ * jointEmbedding a j = 1 := by
  have h := (commonExists a).choose_spec
  unfold jointEmbedding commonMatrix
  rw [← matrixOrbitGram (initialHighest a) (scaledHighest a j)
    (matchLength _ _ (seedLength a j)) _ h.1,h.2.2,modelIso]

theorem jointTensor (a : Diagram d n) (j : Fin (multiplicity a)) (X : CMatrix (Fin d)) :
    tensorPowMatrix X n * jointEmbedding a j = jointEmbedding a j * repAction a X := by
  have h := (commonExists a).choose_spec
  apply matrixOrbitIntertwine (initialHighest a) (scaledHighest a j)
    (matchLength _ _ (seedLength a j)) _ h.1
  rw [h.2.2]
  exact modelIntertwine _ _ _

theorem jointPermutation (a : Diagram d n) (j : Fin (multiplicity a)) (σ : Equiv.Perm (Fin n)) :
    placeAction d σ * jointEmbedding a j =
      ∑ k, spechtAction a σ k j • jointEmbedding a k := by
  ext w i
  have he : placeAction d σ *ᵥ ((commonMatrix a i) *ᵥ scaledSeed a j) =
      ∑ k, spechtAction a σ k j • ((commonMatrix a i) *ᵥ scaledSeed a k) := by
    have hc : Commute (placeAction d σ) (commonMatrix a i) := (commonExists a).choose_spec.2.1 i σ
    rw [mulVec_mulVec,hc.eq,← mulVec_mulVec,scaledSeed,mulVec_smul,placeSeed,Finset.smul_sum,
      mulVec_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_comm,mulVec_smul]
    rfl
  rw [Matrix.sum_apply]
  have hh := congrFun he w
  rw [Finset.sum_apply] at hh
  exact hh

end
end TrimmedKeyl487
