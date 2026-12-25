import Papers.TrimmedKeyl487.Envelope

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

/-- 标量必须对所有相同右权的最高权向量同时有效。 -/
def scalarTest (n : ℕ) (lam : Fin d → ℕ) : Submodule ℂ (CMatrix (Word d n)) where
  carrier := {A | ∃ c : ℂ, ∀ (x y : Word d n → ℂ) (mu : Fin d → ℕ),
    Highest lam x → Highest mu y → star y ⬝ᵥ (A *ᵥ x) = c * (star y ⬝ᵥ x)}
  zero_mem' := ⟨0,by intros; rw [zero_mulVec, dotProduct_zero, zero_mul]⟩
  add_mem' := by
    rintro A B ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    intro x y mu hx hy
    rw [add_mulVec, dotProduct_add, ha x y mu hx hy, hb x y mu hx hy, add_mul]
  smul_mem' := by
    rintro a A ⟨b,hb⟩
    refine ⟨a*b,?_⟩
    intro x y mu hx hy
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hb x y mu hx hy, mul_assoc]

theorem scalarLowerLeft (lam : Fin d → ℕ) (A : CMatrix (Word d n)) (i j : Fin d)
    (h : j < i) : genUnit n i j * A ∈ scalarTest n lam := by
  refine ⟨0,?_⟩
  intro x y mu hx hy
  have hz := congrArg star (hy.2 j i h)
  rw [star_mulVec, genUnitStar, star_zero] at hz
  rw [← mulVec_mulVec, dotProduct_mulVec, hz, zero_dotProduct, zero_mul]

theorem scalarUpperRight (lam : Fin d → ℕ) (A : CMatrix (Word d n)) (i j : Fin d)
    (h : i ≤ j) (ha : A ∈ scalarTest n lam) : A * genUnit n i j ∈ scalarTest n lam := by
  obtain ⟨c,hc⟩ := ha
  rcases h.eq_or_lt with rfl | he
  · refine ⟨(lam i : ℂ) * c,?_⟩
    intro x y mu hx hy
    rw [← mulVec_mulVec, hx.1 i, mulVec_smul, dotProduct_smul, smul_eq_mul,
      hc x y mu hx hy, mul_assoc]
  · refine ⟨0,?_⟩
    intro x y mu hx hy
    rw [← mulVec_mulVec, hx.2 i j he, mulVec_zero, dotProduct_zero, zero_mul]

theorem genBracketShort (S : Submodule ℂ (CMatrix (Word d n))) (N : ℕ)
    (hs : ∀ l : UnitsList d, l.length ≤ N → genProduct n l ∈ S)
    (i j : Fin d) (p q : UnitsList d) (hp : p.length + q.length ≤ N) :
    genProduct n p * (genUnit n i j * genProduct n q - genProduct n q * genUnit n i j) ∈ S := by
  induction q generalizing p with
  | nil => simp [genProduct]
  | cons a q ih =>
    obtain ⟨k,l⟩ := a
    rw [List.length_cons] at hp
    have one (a b : Fin d) :
        genProduct n p * genUnit n a b * genProduct n q ∈ S := by
      have ht := hs (p ++ (a,b)::q) (by rw [List.length_append,List.length_cons]; omega)
      rwa [genProductAppend, genProduct, ← Matrix.mul_assoc] at ht
    have hc : genProduct n p * (genUnit n i j * genUnit n k l - genUnit n k l * genUnit n i j) *
        genProduct n q ∈ S := by
      rw [genUnitBracket, Matrix.mul_sub, Matrix.sub_mul]
      apply S.sub_mem
      · split
        · exact one _ _
        · simp
      · split
        · exact one _ _
        · simp
    have ht := ih (p ++ [(k,l)]) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [genProductAppend, genProduct, genProduct, Matrix.mul_one] at ht
    have hb := S.add_mem hc ht
    rw [genProduct]
    convert hb using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel

theorem productsScalar (n : ℕ) (lam : Fin d → ℕ) (l : UnitsList d) :
    genProduct n l ∈ scalarTest n lam := by
  suffices ∀ N : ℕ, ∀ q : UnitsList d, q.length ≤ N → genProduct n q ∈ scalarTest n lam from
    this l.length l le_rfl
  intro N
  induction N with
  | zero =>
    intro q h
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    subst q
    exact ⟨1,by intros; rw [genProduct,one_mulVec,one_mul]⟩
  | succ N ih =>
    intro q h
    cases q with
    | nil => exact ⟨1,by intros; rw [genProduct,one_mulVec,one_mul]⟩
    | cons a q =>
      obtain ⟨i,j⟩ := a
      rw [List.length_cons, Nat.succ_le_succ_iff] at h
      rw [genProduct]
      rcases le_or_gt i j with hij | hij
      · have ht := genBracketShort _ _ ih i j [] q (by simpa using h)
        rw [genProduct, Matrix.one_mul] at ht
        have he := (scalarTest n lam).add_mem ht (scalarUpperRight lam _ i j hij (ih q h))
        rwa [sub_add_cancel] at he
      · exact scalarLowerLeft lam _ _ _ hij

theorem copiesScalar (n : ℕ) (lam : Fin d → ℕ) (A : CMatrix (Fin d)) :
    tensorPowMatrix A n ∈ scalarTest n lam := by
  have h : envelope d n ≤ scalarTest n lam := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact productsScalar n lam l
  exact h (tensorMem A n)

theorem copiesStar (A : CMatrix (Fin d)) (n : ℕ) :
    (tensorPowMatrix A n)ᴴ = tensorPowMatrix Aᴴ n := by
  ext x y
  simp [conjTranspose_apply, copiesEntry]

theorem highestGram (n : ℕ) (lam : Fin d → ℕ) (X Y : CMatrix (Fin d)) :
    ∃ c : ℂ, ∀ (x y : Word d n → ℂ) (mu : Fin d → ℕ),
      Highest lam x → Highest mu y →
      star (tensorPowMatrix Y n *ᵥ y) ⬝ᵥ (tensorPowMatrix X n *ᵥ x) = c * (star y ⬝ᵥ x) := by
  obtain ⟨c,hc⟩ := copiesScalar n lam (Yᴴ * X)
  refine ⟨c,?_⟩
  intro x y mu hx hy
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, copiesStar, ← tensorPowMatrix_mul]
  exact hc x y mu hx hy

end
end TrimmedKeyl487
