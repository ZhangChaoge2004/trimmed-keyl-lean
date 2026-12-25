import Papers.TrimmedKeyl487.Invariant

open QIT QIT.TensorPower Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

abbrev UnitsList (d : ℕ) := List (Fin d × Fin d)

def genProduct (n : ℕ) : UnitsList d → CMatrix (Word d n)
  | [] => 1
  | (i,j) :: l => genUnit n i j * genProduct n l

theorem genProductAppend (n : ℕ) (l m : UnitsList d) :
    genProduct n (l ++ m) = genProduct n l * genProduct n m := by
  induction l with
  | nil => simp [genProduct]
  | cons a l ih =>
    obtain ⟨i,j⟩ := a
    rw [List.cons_append, genProduct, genProduct, ih, Matrix.mul_assoc]

def envelope (d n : ℕ) : Submodule ℂ (CMatrix (Word d n)) :=
  Submodule.span ℂ (Set.range (genProduct (d := d) n))

theorem productMem (n : ℕ) (l : UnitsList d) : genProduct n l ∈ envelope d n :=
  Submodule.subset_span (Set.mem_range_self l)

theorem unitProductMem (n : ℕ) (i j : Fin d) : genUnit n i j ∈ envelope d n := by
  simpa only [genProduct, Matrix.mul_one] using productMem n [(i,j)]

theorem envelopeMul {A B : CMatrix (Word d n)} (ha : A ∈ envelope d n) (hb : B ∈ envelope d n) :
    A * B ∈ envelope d n := by
  unfold envelope at ha hb
  induction ha using Submodule.span_induction with
  | mem A he =>
    obtain ⟨l,rfl⟩ := he
    induction hb using Submodule.span_induction with
    | mem B h =>
      obtain ⟨m,rfl⟩ := h
      rw [← genProductAppend]
      exact productMem _ _
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hx
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

def genLinear (d n : ℕ) : CMatrix (Fin d) →ₗ[ℂ] CMatrix (Word d n) where
  toFun X := copyGenerator X n
  map_add' X Y := genAdd X Y n
  map_smul' c X := genSMul c X n

theorem genCoordinates (A : CMatrix (Fin d)) (n : ℕ) :
    copyGenerator A n = ∑ i, ∑ j, A i j • genUnit n i j := by
  change genLinear d n A = _
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he := (genLinear d n).map_smul (A i j) (single i j 1)
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using! he

theorem generatorMem (A : CMatrix (Fin d)) (n : ℕ) : copyGenerator A n ∈ envelope d n := by
  rw [genCoordinates]
  exact Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (unitProductMem n i j)))

theorem envelopeExp {A : CMatrix (Word d n)} (ha : A ∈ envelope d n) : exp A ∈ envelope d n := by
  have hp (k : ℕ) : A ^ k ∈ envelope d n := by
    induction k with
    | zero => rw [pow_zero]; exact productMem n []
    | succ k ih => rw [pow_succ]; exact envelopeMul ih ha
  have hs := exp_series_hasSum_exp' (𝕂 := ℂ) A
  refine (envelope d n).closed_of_finiteDimensional.mem_of_tendsto hs ?_
  exact Filter.Eventually.of_forall fun s => Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (hp k)

theorem tensorMem (A : CMatrix (Fin d)) (n : ℕ) : tensorPowMatrix A n ∈ envelope d n := by
  apply allCopiesOfExp
  intro X
  have he := expCopyGenerator X 1 n
  rw [one_smul, one_smul] at he
  rw [← he]
  exact envelopeExp (generatorMem X n)

theorem genProductPreserves {L : Submodule ℂ (Word d n → ℂ)} (hi : GenInvariant L)
    (l : UnitsList d) {x : Word d n → ℂ} (hx : x ∈ L) : genProduct n l *ᵥ x ∈ L := by
  induction l with
  | nil => simpa only [genProduct, one_mulVec] using hx
  | cons a l ih =>
    obtain ⟨i,j⟩ := a
    rw [genProduct, ← mulVec_mulVec]
    exact hi i j _ ih

theorem invariantIff {L : Submodule ℂ (Word d n → ℂ)} :
    GenInvariant L ↔ TensorInvariant L := by
  constructor
  · intro hi X x hx
    have hm := tensorMem X n
    unfold envelope at hm
    generalize tensorPowMatrix X n = A at hm ⊢
    induction hm using Submodule.span_induction with
    | mem A ha =>
      obtain ⟨l,rfl⟩ := ha
      exact genProductPreserves hi l hx
    | zero => rw [zero_mulVec]; exact L.zero_mem
    | add A B _ _ ha hb => rw [add_mulVec]; exact L.add_mem ha hb
    | smul a A _ ha => rw [smul_mulVec]; exact L.smul_mem a ha
  · intro hi i j
    exact tensorGenInvariant hi (single i j 1)

end
end TrimmedKeyl487
