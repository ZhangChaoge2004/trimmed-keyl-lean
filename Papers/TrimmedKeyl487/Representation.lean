import Papers.TrimmedKeyl487.JointBlocks

open QIT QIT.TensorPower Matrix NormedSpace
open scoped ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def directEmbedding (a : Diagram d n) : Matrix (Word d n) (RepIndex a) ℂ :=
  modelEmbedding (heights a) (diagramOrder a)

theorem directCompression (a : Diagram d n) (X : CMatrix (Fin d)) :
    (directEmbedding a)ᴴ * tensorPowMatrix X n * directEmbedding a = repAction a X :=
  modelCompression _ _ _

theorem repPolynomial (a : Diagram d n) (X : CMatrix (Fin d)) (i j : RepIndex a) :
    repAction a X i j =
      ∑ u : Word d n, ∑ v : Word d n, star (directEmbedding a u i) * directEmbedding a v j *
        ∏ p, X (tensorPowerEquiv n u p) (tensorPowerEquiv n v p) := by
  rw [← directCompression,Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [conjTranspose_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [copiesEntry]
  ring

theorem repHolomorphic (a : Diagram d n) (i j : RepIndex a) :
    AnalyticOnNhd ℂ (fun X => repAction a X i j) Set.univ := by
  let f : CMatrix (Word d n) →ₗ[ℂ] ℂ :=
    { toFun := fun Z => ((directEmbedding a)ᴴ * Z * directEmbedding a) i j
      map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul];rfl
      map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul];rfl }
  have he : (fun X => repAction a X i j) = fun X => f (tensorPowMatrix X n) := by
    funext X
    exact congrArg (fun Z : CMatrix (RepIndex a) => Z i j) (directCompression a X).symm
  rw [he]
  exact analyticCopies n f

theorem repInverse (a : Diagram d n) (X Y : CMatrix (Fin d)) (h : X * Y = 1) :
    repAction a X * repAction a Y = 1 ∧ repAction a Y * repAction a X = 1 := by
  unfold repAction
  rw [← modelMul,h,modelOne,← modelMul,_root_.mul_eq_one_comm.mp h,modelOne]
  exact ⟨rfl,rfl⟩

theorem repUnitary (a : Diagram d n) (U : CMatrix (Fin d)) (hu : U ∈ unitary _) :
    repAction a U ∈ unitary _ := by
  rw [Unitary.mem_iff] at hu ⊢
  have ht := repInverse a Uᴴ U hu.1
  unfold repAction at *
  rw [modelStar] at ht
  exact ht

theorem repIrreducible (a : Diagram d n) (L : Submodule ℂ (RepIndex a → ℂ))
    (hi : ∀ (U : CMatrix (Fin d)), U ∈ unitary _ → ∀ x ∈ L, repAction a U *ᵥ x ∈ L)
    (hn : L ≠ ⊥) : L = ⊤ := by
  let j : Fin (multiplicity a) := ⟨0,multiplicityPos a⟩
  let W := seedEmbedding a j
  have hj : Function.Injective W.mulVecLin := by
    apply Function.LeftInverse.injective (g := fun y => Wᴴ *ᵥ y)
    intro v
    change Wᴴ *ᵥ W *ᵥ v = v
    rw [mulVec_mulVec,show Wᴴ * W = 1 from seedEmbeddingIso a j,one_mulVec]
  have he : L.map W.mulVecLin = orbit (seed a j) := by
    apply orbitIrreducible (seedHighest a j)
    · intro U hu x hx
      obtain ⟨y,hy,rfl⟩ := hx
      refine ⟨repAction a U *ᵥ y,hi U hu y hy,?_⟩
      rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec]
      rw [show tensorPowMatrix U n * W = W * repAction a U from seedEmbeddingAction a j U]
    · rw [← seedImage]
      exact LinearMap.map_le_range
    · obtain ⟨x,hx,hz⟩ := (Submodule.ne_bot_iff _).mp hn
      exact (Submodule.ne_bot_iff _).mpr
        ⟨W.mulVecLin x,⟨x,hx,rfl⟩,fun eq => hz (hj (eq.trans (map_zero _).symm))⟩
  apply top_unique
  intro x _
  have hx : W.mulVecLin x ∈ L.map W.mulVecLin := by
    rw [he,← seedImage]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy,heq⟩ := hx
  exact hj heq ▸ hy

def repGenerator (a : Diagram d n) (A : CMatrix (Fin d)) :=
  (directEmbedding a)ᴴ * copyGenerator A n * directEmbedding a

theorem compressionDerivative (a : Diagram d n) (A : CMatrix (Fin d))
    (W : Matrix (Word d n) (RepIndex a) ℂ)
    (hw : ∀ X, Wᴴ * tensorPowMatrix X n * W = repAction a X) (i j : RepIndex a) :
    HasDerivAt (fun t : ℂ => repAction a (1 + t • A) i j)
      ((Wᴴ * copyGenerator A n * W) i j) 0 := by
  simp only [← hw,Matrix.mul_assoc]
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum (fun x _ =>
    (tensorActionDeriv A (W.col j) x).const_mul (Wᴴ i x))

theorem repDerivative (a : Diagram d n) (A : CMatrix (Fin d)) (i j : RepIndex a) :
    HasDerivAt (fun t : ℂ => repAction a (1 + t • A) i j) (repGenerator a A i j) 0 :=
  compressionDerivative a A _ (directCompression a) i j

theorem uniqueGenerator (a : Diagram d n) (A : CMatrix (Fin d))
    (W : Matrix (Word d n) (RepIndex a) ℂ)
    (hw : ∀ X, Wᴴ * tensorPowMatrix X n * W = repAction a X) :
    Wᴴ * copyGenerator A n * W = repGenerator a A := by
  ext i j
  exact (compressionDerivative a A W hw i j).unique (repDerivative a A i j)

theorem physicalGenerator (a : Diagram d n) (A : CMatrix (Fin d)) :
    blockGenerator (physicalBlocks d n) A a = repGenerator a A := by
  rw [blockGenerator,dite_eq_left (multiplicityPos a)]
  exact uniqueGenerator a A _ (fun X => blockCompression (physicalBlocks d n) X a _)

theorem repExponential (a : Diagram d n) (A : CMatrix (Fin d)) (t : ℝ) :
    repAction a (exp (t • A)) = exp (t • repGenerator a A) := by
  let j : Fin (multiplicity a) := ⟨0,multiplicityPos a⟩
  have he := blockImageExp (jointBlocks d n) A a j t
  rw [uniqueGenerator a A _ (fun X => blockCompression (jointBlocks d n) X a j)] at he
  exact he

theorem repTraceExp (n : ℕ) (ρ A : CMatrix (Fin d)) (t : ℝ) :
    (∑ a : Diagram d n, (multiplicity a : ℂ) *
      (exp (t • repGenerator a A) * repAction a ρ).trace) = (ρ * exp (t • A)).trace ^ n := by
  rw [trace_mul_comm ρ,← blockMass (jointBlocks d n)]
  apply Finset.sum_congr rfl
  intro a _
  rw [jointState,trace_smul,nsmul_eq_mul,← repExponential]
  unfold repAction
  rw [modelMul]

theorem repTraceNonnegative (a : Diagram d n) {ρ A : CMatrix (Fin d)} (hp : ρ.PosSemidef)
    (ha : A.IsHermitian) (t : ℝ) :
    0 ≤ (exp (t • repGenerator a A) * repAction a ρ).trace := by
  let H := (t/2) • A
  let B := repAction a (exp H)
  have hh : (exp H).IsHermitian := (ha.smul (show IsSelfAdjoint (t/2) from rfl)).exp
  have hb : Bᴴ = B := by
    unfold B repAction
    rw [← modelStar,hh.eq]
  have he : B * B = exp (t • repGenerator a A) := by
    rw [← repExponential]
    unfold B repAction
    rw [← modelMul,← Matrix.exp_add_of_commute _ _ (Commute.refl H)]
    unfold H
    rw [← add_smul,add_halves]
  have ht := ((physicalPositive a hp).conjTranspose_mul_mul_same B).trace_nonneg
  rwa [hb,trace_mul_comm,← Matrix.mul_assoc,he] at ht

theorem repTraceRestore (n : ℕ) {ρ A : CMatrix (Fin d)} (hp : ρ.PosSemidef)
    (ha : A.IsHermitian) (t : ℝ) (s : Finset (Diagram d n)) :
    (∑ a ∈ s, (exp (t • repGenerator a A) * blockState (jointBlocks d n) a ρ).trace.re) ≤
      (ρ * exp (t • A)).trace.re ^ n := by
  have he (a : Diagram d n) :
      (exp (t • repGenerator a A) * blockState (jointBlocks d n) a ρ).trace.re =
      (multiplicity a : ℝ) * (exp (t • repGenerator a A) * repAction a ρ).trace.re := by
    rw [jointState,Matrix.mul_smul,trace_smul,nsmul_eq_mul,Complex.mul_re,
      Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  simp_rw [he]
  have ht := physicalTraceExp n hp.isHermitian ha t
  simp_rw [physicalGenerator] at ht
  rw [← ht]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Complex.nonneg_iff.mp (repTraceNonnegative a hp ha t)).1)

end
end TrimmedKeyl487
