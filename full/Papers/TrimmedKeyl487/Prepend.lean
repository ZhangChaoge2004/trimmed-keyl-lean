import Papers.TrimmedKeyl487.AlternatingTrace
import Papers.TrimmedKeyl487.ColumnCount

open QIT QIT.TensorPower Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d h k n : ℕ} (hd : h ≤ d) (u : Fin k → Fin (d+1))

def prependColumn (hd : h ≤ d) (u : Fin k → Fin (d+1)) : Fin (k+1) → Fin (d+1) :=
  Fin.cons ⟨h,Nat.lt_succ_of_le hd⟩ u

theorem prependRows (i : Fin d) :
    rowSize (prependColumn hd u) i = (if i.val < h then 1 else 0) + rowSize u i := by
  have he {l : ℕ} (v : Fin l → Fin (d+1)) :
      rowSize v i = ∑ j, if i.val < (v j).val then 1 else 0 := by simp [rowSize]
  rw [he,he u,Fin.sum_univ_succ]
  rfl

theorem prependShape (a : Diagram d n) (hh : columnHeight (rows a) = h) :
    rowSize (prependColumn hd (heights (deleteColumn a hh))) = rows a := by
  funext i
  rw [prependRows,heightsRows]
  have he := columnRestore (rowsAntitone a) i
  rw [hh] at he
  exact he

def prependIndex : FlagIndices (prependColumn hd u) ≃ (Fin h → Fin d) × FlagIndices u :=
  (Fin.consEquiv (fun j => Fin (prependColumn hd u j).val → Fin d)).symm

def splitWord (e : Slots (prependColumn hd u) ≃ Fin n) :
    Word d n ≃ (Fin h → Fin d) × FlagIndices u :=
  (flagEquiv (prependColumn hd u) e).trans (prependIndex hd u)

theorem prependFlag (e : Slots (prependColumn hd u) ≃ Fin n) (X : CMatrix (Fin d)) :
    wordFlag (prependColumn hd u) e X =
      (pairVector (columnMinor hd X) (flagAmplitude u X)) ∘ (splitWord hd u e) := by
  funext w
  rw [wordFlag,Function.comp_apply,flagAmplitude,Fin.prod_univ_succ]
  rfl

theorem prependTensor (e : Slots (prependColumn hd u) ≃ Fin n) (X : CMatrix (Fin d)) :
    tensorPowMatrix X n = (tensorPowMatrixPi X h ⊗ₖ flagTensorAction u X).submatrix
      (splitWord hd u e) (splitWord hd u e) := by
  rw [copiesByColumn (prependColumn hd u) e]
  ext i j
  rw [submatrix_apply,flagTensorAction,Fin.prod_univ_succ]
  rfl

def columnProjection (h : ℕ) (u : Fin k → Fin (d+1)) :=
  alternatingProj d h ⊗ₖ (modelBasis u * (modelBasis u)ᴴ)

theorem columnProjectionStar (h : ℕ) :
    (columnProjection h u)ᴴ = columnProjection h u := by
  rw [columnProjection,conjTranspose_kronecker,conjTranspose_mul,conjTranspose_conjTranspose,
    alternatingProjStar]

theorem columnProjectionIdem (h : ℕ) :
    columnProjection h u * columnProjection h u = columnProjection h u := by
  rw [columnProjection,← mul_kronecker_mul,alternatingProjIdem,Matrix.mul_assoc,
    ← Matrix.mul_assoc (modelBasis u)ᴴ,show (modelBasis u)ᴴ * modelBasis u = 1 from basisIso _,
    Matrix.one_mul]

def wordProjection (e : Slots (prependColumn hd u) ≃ Fin n) :=
  (columnProjection h u).submatrix (splitWord hd u e) (splitWord hd u e)

theorem wordProjectionActs (e : Slots (prependColumn hd u) ≃ Fin n) (X : CMatrix (Fin d)) :
    wordProjection hd u e *ᵥ wordFlag (prependColumn hd u) e X =
      wordFlag (prependColumn hd u) e X := by
  have ha : alternatingProj d h *ᵥ columnMinor hd X = columnMinor hd X :=
    alternatingProjApplies X (Fin.castLE hd)
  have he : wordFlag (prependColumn hd u) e X ∘ (splitWord hd u e).symm =
      pairVector (columnMinor hd X) (flagAmplitude u X) := by
    funext i
    simp [prependFlag]
  rw [wordProjection,submatrix_mulVec_equiv,he,columnProjection,pairAction,ha,flagResolution,
    prependFlag]

theorem wordProjectionOrbit (e : Slots (prependColumn hd u) ≃ Fin n)
    {x : Word d n → ℂ} (hx : x ∈ orbit (wordFlag (prependColumn hd u) e 1)) :
    wordProjection hd u e *ᵥ x = x := by
  unfold orbit at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X,rfl⟩ := hx
    dsimp only
    rw [wordFlagAction,Matrix.mul_one,wordProjectionActs]
  | zero => exact mulVec_zero _
  | add x y _ _ hx hy => rw [mulVec_add,hx,hy]
  | smul c x _ hx => rw [mulVec_smul,hx]

end
end TrimmedKeyl487
