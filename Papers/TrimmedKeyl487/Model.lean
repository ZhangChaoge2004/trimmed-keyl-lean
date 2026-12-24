import Papers.TrimmedKeyl487.Shape
import Mathlib.Analysis.InnerProductSpace.PiL2

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section

variable {ι : Type} [Fintype ι]

def euclideanPart (L : Submodule ℂ (ι → ℂ)) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  L.comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap

abbrev dimPart (L : Submodule ℂ (ι → ℂ)) := Module.finrank ℂ (euclideanPart L)

def partBasis (L : Submodule ℂ (ι → ℂ)) :=
  stdOrthonormalBasis ℂ (euclideanPart L)

def basisMatrix (L : Submodule ℂ (ι → ℂ)) : Matrix ι (Fin (dimPart L)) ℂ :=
  fun i j => ((partBasis L j).val).ofLp i

theorem basisCol (L : Submodule ℂ (ι → ℂ)) (j : Fin (dimPart L)) :
    (basisMatrix L).col j ∈ L := (partBasis L j).property

theorem basisIso (L : Submodule ℂ (ι → ℂ)) :
    (basisMatrix L)ᴴ * basisMatrix L = 1 := by
  ext i j
  have hm := orthonormal_iff_ite.mp (partBasis L).orthonormal i j
  rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hm
  rw [one_apply]
  exact hm

theorem basisResolves (L : Submodule ℂ (ι → ℂ)) {x : ι → ℂ} (hx : x ∈ L) :
    (basisMatrix L * (basisMatrix L)ᴴ).mulVec x = x := by
  let y : euclideanPart L := ⟨WithLp.toLp 2 x, hx⟩
  let F : euclideanPart L →ₗ[ℂ] (ι → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap.comp (euclideanPart L).subtype
  have hs := congrArg F ((partBasis L).sum_repr' y)
  rw [map_sum] at hs
  simp only [map_smul, Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at hs
  rw [← mulVec_mulVec]
  funext i
  have hi := congrFun hs i
  rw [Finset.sum_apply] at hi
  refine Eq.trans ?_ hi
  change ∑ j, basisMatrix L i j * ((basisMatrix L)ᴴ *ᵥ x) j = _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  change (star (partBasis L j).val.ofLp ⬝ᵥ x) * basisMatrix L i j = (x ⬝ᵥ star (partBasis L j).val.ofLp) * basisMatrix L i j
  rw [dotProduct_comm]

theorem dimPartPos (L : Submodule ℂ (ι → ℂ)) {x : ι → ℂ} (hx : x ∈ L) (hn : x ≠ 0) :
    0 < dimPart L := by
  apply Module.finrank_pos_iff.mpr
  let y : euclideanPart L := ⟨WithLp.toLp 2 x,hx⟩
  exact ⟨y, 0, fun he => hn (congrArg (fun z : euclideanPart L => z.val.ofLp) he)⟩

theorem basisIntertwine (L : Submodule ℂ (ι → ℂ)) (D : CMatrix ι)
    (hs : ∀ x ∈ L, D.mulVec x ∈ L) :
    D * basisMatrix L = basisMatrix L * ((basisMatrix L)ᴴ * D * basisMatrix L) := by
  rw [Matrix.mul_assoc (basisMatrix L)ᴴ, ← Matrix.mul_assoc]
  ext i j
  have hv := basisResolves L (hs _ (basisCol L j))
  rw [← mulVec_single_one, mulVec_mulVec _ D, mulVec_mulVec, mulVec_single_one, mulVec_single_one] at hv
  exact congrFun hv.symm i

variable {d k n r : ℕ}

abbrev ModelIndex (h : Fin k → Fin (d+1)) := Fin (dimPart (flagSpan h))

def modelBasis (h : Fin k → Fin (d+1)) := basisMatrix (flagSpan h)

def modelAction (h : Fin k → Fin (d+1)) (X : CMatrix (Fin d)) : CMatrix (ModelIndex h) :=
  (modelBasis h)ᴴ * flagTensorAction h X * modelBasis h

def modelEmbedding (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n) :
    Matrix (TensorPower (Fin d) n) (ModelIndex h) ℂ :=
  (modelBasis h).submatrix (flagEquiv h e) id

theorem modelDimPos (h : Fin k → Fin (d+1)) : 0 < dimPart (flagSpan h) :=
  dimPartPos _ (Submodule.subset_span (Set.mem_range_self (f := flagAmplitude h) 1)) (flagNonzero h)

theorem flagInvariant (h : Fin k → Fin (d+1)) (X : CMatrix (Fin d)) :
    ∀ x ∈ flagSpan h, (flagTensorAction h X).mulVec x ∈ flagSpan h := by
  intro x hx
  change x ∈ Submodule.span ℂ (Set.range (flagAmplitude h)) at hx
  induction hx using Submodule.span_induction with
  | mem x hmem =>
    obtain ⟨U,rfl⟩ := hmem
    rw [tensorActionOnFlag]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx

theorem modelBasisAction (h : Fin k → Fin (d+1)) (X : CMatrix (Fin d)) :
    flagTensorAction h X * modelBasis h = modelBasis h * modelAction h X :=
  basisIntertwine _ _ (flagInvariant h X)

theorem modelIso (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n) :
    (modelEmbedding h e)ᴴ * modelEmbedding h e = 1 := by
  unfold modelEmbedding
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  exact basisIso _

theorem modelIntertwine (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n)
    (X : CMatrix (Fin d)) :
    tensorPowMatrix X n * modelEmbedding h e = modelEmbedding h e * modelAction h X := by
  unfold modelEmbedding
  rw [copiesByColumn h e, submatrix_mul_equiv, modelBasisAction]
  ext i j
  rfl

theorem modelCompression (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n)
    (X : CMatrix (Fin d)) :
    (modelEmbedding h e)ᴴ * tensorPowMatrix X n * modelEmbedding h e = modelAction h X :=
  copyFlagCompression h e X _

theorem modelOne (h : Fin k → Fin (d+1)) : modelAction h 1 = 1 := by
  let e := slotOrder h rfl
  rw [← modelCompression h e, tensorPowMatrix_one, Matrix.mul_one, modelIso]

theorem modelMul (h : Fin k → Fin (d+1)) (X Y : CMatrix (Fin d)) :
    modelAction h (X * Y) = modelAction h X * modelAction h Y := by
  let e := slotOrder h rfl
  rw [← modelCompression h e, tensorPowMatrix_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (tensorPowMatrix Y _), modelIntertwine, ← Matrix.mul_assoc, modelCompression]

theorem modelStar (h : Fin k → Fin (d+1)) (X : CMatrix (Fin d)) :
    modelAction h Xᴴ = (modelAction h X)ᴴ := by
  have he : flagTensorAction h Xᴴ = (flagTensorAction h X)ᴴ := by
    ext I J
    simp [flagTensorAction, conjTranspose_apply]
  unfold modelAction
  rw [he, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem modelRankHeights (h : Fin k → Fin (d+1)) (ρ : CMatrix (Fin d)) (hr : ρ.rank ≤ r)
    (m : ℕ) (hp : (m : ℂ) * (modelAction h ρ).trace ≠ 0) :
    ∀ b, (h b).val ≤ r :=
  nonzeroLabelHeights h ρ hr (modelBasis h) (basisCol _) m hp

theorem modelRankRows (h : Fin k → Fin (d+1)) (ρ : CMatrix (Fin d)) (hr : ρ.rank ≤ r)
    (m : ℕ) (hp : (m : ℂ) * (modelAction h ρ).trace ≠ 0) : rowCount h ≤ r :=
  rowCountBound h (modelRankHeights h ρ hr m hp)

theorem modelShortRows (h : Fin k → Fin (d+1)) (hh : Antitone h) (ρ : CMatrix (Fin d))
    (hr : ρ.rank ≤ r) (m : ℕ) (hp : (m : ℂ) * (modelAction h ρ).trace ≠ 0) (K : ℕ) :
    rowCount (shortCols h K) ≤ min K r :=
  (trimmedRowBound h hh K).trans (min_le_min le_rfl (modelRankRows h ρ hr m hp))

theorem modelPure (h : Fin k → Fin (d+1)) (hh : Antitone h) (ρ : CMatrix (Fin d))
    (hr : ρ.rank ≤ 1) (m : ℕ) (hp : (m : ℂ) * (modelAction h ρ).trace ≠ 0)
    (K : ℕ) (hk : 1 ≤ K) :
    (∀ i : Fin d, rowSize h i = if i.val = 0 then ∑ b, (h b).val else 0) ∧
    rowSize (shortCols h K) = rowSize h ∧ discarded h K = 0 := by
  have ph := pureShape h (modelRankHeights h ρ hr m hp)
  exact ⟨ph.1, noLongColumn h hh K (ph.2 K hk)⟩

end
end TrimmedKeyl487
