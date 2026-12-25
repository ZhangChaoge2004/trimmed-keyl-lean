import Papers.TrimmedKeyl487.HookBudget

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def casimirOp (d n : ℕ) : CMatrix (Word d n) :=
  ∑ i : Fin d, ∑ j : Fin d, genUnit n i j * genUnit n j i

theorem casimirCommutes (n : ℕ) (k l : Fin d) :
    casimirOp d n * genUnit n k l = genUnit n k l * casimirOp d n := by
  have h (i j : Fin d) :
      genUnit n i j * genUnit n j i * genUnit n k l -
        genUnit n k l * (genUnit n i j * genUnit n j i) =
      (if j = k then genUnit n i l * genUnit n j i else 0) -
        (if l = i then genUnit n k j * genUnit n j i else 0) +
      ((if i = k then genUnit n i j * genUnit n j l else 0) -
        (if l = j then genUnit n i j * genUnit n k i else 0)) := by
    calc
      _ = (genUnit n i j * genUnit n k l - genUnit n k l * genUnit n i j) * genUnit n j i +
          genUnit n i j * (genUnit n j i * genUnit n k l - genUnit n k l * genUnit n j i) := by
            rw [Matrix.sub_mul,Matrix.mul_sub]
            simp only [Matrix.mul_assoc]
            abel
      _ = _ := by
        rw [genUnitBracket,genUnitBracket,Matrix.sub_mul,Matrix.mul_sub]
        simp only [ite_mul,mul_ite,Matrix.zero_mul,Matrix.mul_zero]
  rw [← sub_eq_zero,casimirOp]
  simp only [Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib,h]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin d =>
          if l = i then genUnit n k j * genUnit n j i else 0),
      Finset.sum_comm (f := fun i j : Fin d =>
          if i = k then genUnit n i j * genUnit n j l else 0)]
  simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  abel

theorem casimirEnvelope {A : CMatrix (Word d n)} (ha : A ∈ envelope d n) :
    casimirOp d n * A = A * casimirOp d n := by
  unfold envelope at ha
  induction ha using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨l,rfl⟩ := ha
    induction l with
    | nil => rw [genProduct,Matrix.mul_one,Matrix.one_mul]
    | cons p l ih =>
      obtain ⟨i,j⟩ := p
      rw [genProduct,← Matrix.mul_assoc,casimirCommutes,Matrix.mul_assoc,ih,Matrix.mul_assoc]
  | zero => rw [Matrix.mul_zero,Matrix.zero_mul]
  | add A B _ _ ha hb => rw [Matrix.mul_add,Matrix.add_mul,ha,hb]
  | smul c A _ ha => rw [Matrix.mul_smul,Matrix.smul_mul,ha]

theorem casimirRaising {lam : Fin d → ℕ} {x : Word d n → ℂ} (hx : Highest lam x) (i j : Fin d) :
    genUnit n i j *ᵥ genUnit n j i *ᵥ x =
      ((if j = i then (lam i : ℂ)^2 else 0) +
       (if i < j then (lam i : ℂ) - lam j else 0)) • x := by
  rcases lt_trichotomy i j with hij|hij|hij
  · have he := congrArg (fun M : CMatrix (Word d n) => M *ᵥ x) (genUnitPair n i j)
    simp only [sub_mulVec,← mulVec_mulVec,hx.2 i j hij,mulVec_zero,sub_zero,hx.1 i,hx.1 j] at he
    rw [he,ite_eq_right hij.ne',ite_eq_left hij,zero_add,sub_smul]
  · subst j
    rw [ite_eq_left rfl,ite_eq_right (lt_irrefl _),add_zero,hx.1,mulVec_smul,hx.1,
      smul_smul,sq]
  · rw [hx.2 j i hij,mulVec_zero,ite_eq_right hij.ne,ite_eq_right hij.not_gt,zero_add,zero_smul]

theorem casimirHighest {lam : Fin d → ℕ} {x : Word d n → ℂ} (hx : Highest lam x) :
    casimirOp d n *ᵥ x = (casimirPairs lam : ℂ) • x := by
  simp only [casimirOp,Matrix.sum_mulVec,← mulVec_mulVec,casimirRaising hx,← Finset.sum_smul]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,casimirPairs,
    Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast,
    apply_ite Complex.ofReal,Complex.ofReal_sub,Complex.ofReal_zero]

theorem casimirOrbit {lam : Fin d → ℕ} {x y : Word d n → ℂ}
    (hx : Highest lam x) (hy : y ∈ orbit x) :
    casimirOp d n *ᵥ y = (casimirPairs lam : ℂ) • y := by
  obtain ⟨A,ha,rfl⟩ := orbitCharacterization.mp hy
  rw [mulVec_mulVec,casimirEnvelope ha,← mulVec_mulVec,casimirHighest hx,mulVec_smul]

theorem casimirIrrep (a : Diagram d n) (j : Fin (multiplicity a)) :
    casimirOp d n * seedEmbedding a j =
      (casimirPairs (rows a) : ℂ) • seedEmbedding a j := by
  ext w i
  exact congrFun (casimirOrbit (seedHighest a j) (seedEmbeddingCol a j i)) w

end
end TrimmedKeyl487
