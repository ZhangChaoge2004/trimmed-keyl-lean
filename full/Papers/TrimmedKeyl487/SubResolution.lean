import Papers.TrimmedKeyl487.SubCopies

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ} (L : Submodule ℂ (Word d n → ℂ))

def subResolution : CMatrix (Word d n) :=
  ∑ s : SubCopies L, subEmbedding L s.1 s.2 * (subEmbedding L s.1 s.2)ᴴ

theorem subFixEmbedding (a : Diagram d n) (j : Fin (subMultiplicity L a)) :
    subResolution L * subEmbedding L a j = subEmbedding L a j := by
  rw [subResolution,Matrix.sum_mul,Finset.sum_eq_single (⟨a,j⟩ : SubCopies L)]
  · dsimp only
    rw [Matrix.mul_assoc,subIso,Matrix.mul_one]
  · rintro ⟨b,l⟩ _ hne
    dsimp only
    rw [Matrix.mul_assoc,subOrthogonal L hne,Matrix.mul_zero]
  · simp

theorem subFixSeed (a : Diagram d n) (j : Fin (subMultiplicity L a)) :
    subResolution L *ᵥ subSeed L a j = subSeed L a j := by
  have h := orbitSelf (subSeed L a j)
  rw [← subImage L a j] at h
  obtain ⟨u,hu⟩ := h
  rw [mulVecLin_apply] at hu
  rw [← hu,mulVec_mulVec,subFixEmbedding]

theorem subFixHighest (a : Diagram d n) (x : Word d n → ℂ) (hx : x ∈ L)
    (hh : Highest (rows a) x) : subResolution L *ᵥ x = x := by
  have hm : subResolution L * basisMatrix (subHighest L a) = basisMatrix (subHighest L a) := by
    ext i j
    exact congrFun (subFixSeed L a j) i
  have he := basisResolves (subHighest L a) (show x ∈ subHighest L a from ⟨hx,hh⟩)
  rw [← mulVec_mulVec] at he
  exact (congrArg (subResolution L *ᵥ ·) he).symm.trans (by
    rw [mulVec_mulVec _ (subResolution L),hm,he])

theorem subResolutionCommutes (X : CMatrix (Fin d)) :
    subResolution L * tensorPowMatrix X n = tensorPowMatrix X n * subResolution L := by
  rw [subResolution,Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a,j⟩ _
  dsimp only
  rw [Matrix.mul_assoc,subAdjoint,← Matrix.mul_assoc (tensorPowMatrix X n),subAction,Matrix.mul_assoc]

theorem subResolutionIdem : subResolution L * subResolution L = subResolution L := by
  calc
    _ = ∑ s : SubCopies L, subResolution L *
        (subEmbedding L s.1 s.2 * (subEmbedding L s.1 s.2)ᴴ) := Matrix.mul_sum _ _ _
    _ = _ := by simp_rw [← Matrix.mul_assoc,subFixEmbedding];rfl

theorem subResolutionMem (hi : TensorInvariant L) (x : Word d n → ℂ) :
    subResolution L *ᵥ x ∈ L := by
  rw [subResolution,Matrix.sum_mulVec]
  apply Submodule.sum_mem
  rintro ⟨a,j⟩ _
  rw [← mulVec_mulVec]
  exact subRange L hi a j ⟨_,rfl⟩

theorem subResolutionKernel (hi : TensorInvariant L) :
    L ⊓ LinearMap.ker (subResolution L).mulVecLin = ⊥ := by
  let K := L ⊓ LinearMap.ker (subResolution L).mulVecLin
  have hv : TensorInvariant K := by
    intro X x hx
    have hz : subResolution L *ᵥ x = 0 := hx.2
    refine ⟨hi X x hx.1,?_⟩
    change subResolution L *ᵥ (tensorPowMatrix X n *ᵥ x) = 0
    rw [mulVec_mulVec,subResolutionCommutes,
      ← mulVec_mulVec,hz,mulVec_zero]
  by_contra hn
  obtain ⟨lam,hl,hs,x,hx,hne,hh⟩ := tensorHighest hv hn
  have he := subFixHighest L (⟨lam,hl,hs⟩ : Diagram d n) x hx.1 hh
  exact hne (he.symm.trans hx.2)

theorem subResolutionComplete (hi : TensorInvariant L) {x : Word d n → ℂ} (hx : x ∈ L) :
    subResolution L *ᵥ x = x := by
  have hr : x - subResolution L *ᵥ x ∈ L ⊓ LinearMap.ker (subResolution L).mulVecLin := by
    refine ⟨L.sub_mem hx (subResolutionMem L hi x),?_⟩
    change subResolution L *ᵥ (x - subResolution L *ᵥ x) = 0
    rw [mulVec_sub,mulVec_mulVec,subResolutionIdem,sub_self]
  rw [subResolutionKernel L hi,Submodule.mem_bot,sub_eq_zero] at hr
  exact hr.symm

end
end TrimmedKeyl487
