import Papers.TrimmedKeyl487.SymCopies

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

def rankSlots (y w : Word d n) (i : Fin n) : CMatrix (Fin d) :=
  single (tensorPowerEquiv n y i) (tensorPowerEquiv n w i) 1

theorem rankProduct (y w z u : Word d n) (σ : Equiv.Perm (Fin n)) :
    (∏ i, rankSlots y w (σ i) (tensorPowerEquiv n z i) (tensorPowerEquiv n u i)) =
      placeAction d σ⁻¹ z y * placeAction d σ w u := by
  have ht : (∀ j, tensorPowerEquiv n z (σ⁻¹ j) = tensorPowerEquiv n y j) ↔
      (∀ i, tensorPowerEquiv n y (σ i) = tensorPowerEquiv n z i) := by
    constructor
    · intro h i
      simpa using (h (σ i)).symm
    · intro h j
      simpa using (h (σ⁻¹ j)).symm
  simp only [rankSlots,single_apply,Finset.prod_boole,Finset.mem_univ,forall_const,
    forall_and,placeEntry,ht]
  simp only [ite_and,ite_mul,one_mul,zero_mul]

theorem rankSym (y w z u : Word d n) :
    symCopies (rankSlots y w) z u =
      ∑ σ : Equiv.Perm (Fin n), placeAction d σ z y * placeAction d σ⁻¹ w u := by
  rw [symCopies]
  simp_rw [rankProduct]
  simpa only [Equiv.inv_apply,inv_inv] using Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun σ => placeAction d σ z y * placeAction d σ⁻¹ w u)

def coeffOp (v : Word d n → ℂ) (w : Word d n) :=
  ∑ σ : Equiv.Perm (Fin n), (placeAction d σ⁻¹ *ᵥ v) w • placeAction d σ

theorem coeffCol (v : Word d n → ℂ) (w y : Word d n) :
    (coeffOp v w).col y = symCopies (rankSlots y w) *ᵥ v := by
  funext z
  simp only [coeffOp,Matrix.col_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    mulVec,dotProduct,rankSym,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem coeffOrbit (v : Word d n → ℂ) (w y : Word d n) : (coeffOp v w).col y ∈ orbit v := by
  rw [coeffCol]
  exact symCopiesOrbit _ _

theorem coeffCommute (v : Word d n → ℂ) (w : Word d n) (X : CMatrix (Fin d)) :
    coeffOp v w * tensorPowMatrix X n = tensorPowMatrix X n * coeffOp v w := by
  rw [coeffOp,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg (fun A : CMatrix (Word d n) => (placeAction d σ⁻¹ *ᵥ v) w • A)
    (permutationCopies X n σ⁻¹).eq

variable (a : Diagram d n) (j : Fin (multiplicity a)) (w : Word d n)

theorem coeffRestored :
    seedEmbedding a j * (seedEmbedding a j)ᴴ * coeffOp (seed a j) w =
      coeffOp (seed a j) w := by
  ext z y
  have hm := coeffOrbit (seed a j) w y
  rw [← seedImage] at hm
  obtain ⟨v,hv⟩ := hm
  rw [mulVecLin_apply] at hv
  have he : (seedEmbedding a j * (seedEmbedding a j)ᴴ) *ᵥ (coeffOp (seed a j) w).col y =
      (coeffOp (seed a j) w).col y := by
    rw [← hv,mulVec_mulVec,Matrix.mul_assoc,seedEmbeddingIso,Matrix.mul_one]
  exact congrFun he z

theorem coeffScalar :
    ∃ c : ℂ, (seedEmbedding a j)ᴴ * coeffOp (seed a j) w * seedEmbedding a j =
      c • (1 : CMatrix (RepIndex a)) := by
  apply commutingScalar a
  intro U
  rw [Matrix.mul_assoc _ (seedEmbedding a j),← seedEmbeddingAction,
    ← Matrix.mul_assoc (repAction a U.val),← Matrix.mul_assoc (repAction a U.val),
    ← seedAdjointAction,Matrix.mul_assoc (seedEmbedding a j)ᴴ,
    Matrix.mul_assoc (seedEmbedding a j)ᴴ,← Matrix.mul_assoc (coeffOp _ _),coeffCommute]
  simp only [Matrix.mul_assoc]

theorem coeffTraceScalar :
    ∃ c : ℂ, ∀ {b : ℕ} (J : Matrix (Fin d) (Fin b) ℂ), Jᴴ * J = 1 →
      (tensorPowMatrix (J * Jᴴ) n * coeffOp (seed a j) w).trace = c * sectorDim a b := by
  obtain ⟨c,hc⟩ := coeffScalar a j w
  refine ⟨c,?_⟩
  intro b J hj
  let W := seedEmbedding a j
  let F := coeffOp (seed a j) w
  let P := J * Jᴴ
  calc
    _ = (tensorPowMatrix P n * (W * Wᴴ * F)).trace := by rw [show W * Wᴴ * F = F from coeffRestored a j w]
    _ = (Wᴴ * F * (tensorPowMatrix P n * W)).trace := by
      rw [Matrix.mul_assoc W,← Matrix.mul_assoc,trace_mul_comm]
    _ = _ := by
      rw [show tensorPowMatrix P n * W = W * repAction a P from seedEmbeddingAction _ _ _,
        ← Matrix.mul_assoc,show Wᴴ * F * W = _ from hc,Matrix.smul_mul,Matrix.one_mul,
        trace_smul,smul_eq_mul,show (repAction a P).trace = _ from sectorTrace a hj]

end
end TrimmedKeyl487
