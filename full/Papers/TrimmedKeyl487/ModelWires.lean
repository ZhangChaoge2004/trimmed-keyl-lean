import Papers.TrimmedKeyl487.ModelGenerator
import Papers.TrimmedKeyl487.FlagHighest

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem tensorGenEntry (h : Fin k → Fin (d+1)) (A : CMatrix (Fin d)) (i j : FlagIndices h) :
    HasDerivAt (fun t : ℝ => flagTensorAction h (1+t • A) i j)
      (TKBounds.sectorGenerator h A i j) 0 := by
  let p := fun s : ℝ => (1 : CMatrix (Fin d)) + s • A
  have h0 : p 0 = 1 := by simp [p]
  have hd (a b : Fin d) : HasDerivAt (fun s => p s a b) ((A * p 0) a b) 0 := by
    rw [h0, Matrix.mul_one]
    simpa [p] using (((hasDerivAt_id (0 : ℝ)).smul_const (A a b)).const_add
      ((1 : CMatrix (Fin d)) a b))
  have ht := TKBounds.sectorTensorActionDerivative h p A 0 hd i j
  rw [h0,TKBounds.flagTensorActionOne,Matrix.mul_one] at ht
  exact ht

theorem sectorWires (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n) (A : CMatrix (Fin d)) :
    copyGenerator A n = (TKBounds.sectorGenerator h A).submatrix (flagEquiv h e) (flagEquiv h e) := by
  ext x y
  have ht := tensorEntryDeriv A n x y
  rw [← Complex.ofReal_zero] at ht
  have hr := ht.comp_ofReal
  have he : (fun t : ℝ => tensorPowMatrix (1 + (t : ℂ) • A) n x y) =
      fun t : ℝ => flagTensorAction h (1 + t • A) (flagEquiv h e x) (flagEquiv h e y) := by
    funext t
    rw [Complex.coe_smul,copiesByColumn h e]
    rfl
  rw [he] at hr
  exact hr.unique (tensorGenEntry h A _ _)

theorem modelGeneratorWires (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n) (A : CMatrix (Fin d)) :
    (modelEmbedding h e)ᴴ * copyGenerator A n * modelEmbedding h e = modelGen h A := by
  rw [sectorWires h e,modelEmbedding,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
    submatrix_id_id]
  rfl

theorem modelGenDerivative (h : Fin k → Fin (d+1)) (A : CMatrix (Fin d)) (i j : ModelIndex h) :
    HasDerivAt (fun t : ℂ => modelAction h (1 + t • A) i j) (modelGen h A i j) 0 := by
  let e := slotOrder h rfl
  simp only [← modelCompression h e,← modelGeneratorWires h e,Matrix.mul_assoc]
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum (fun x _ =>
    (tensorActionDeriv A ((modelEmbedding h e).col j) x).const_mul ((modelEmbedding h e)ᴴ i x))

end
end TrimmedKeyl487
