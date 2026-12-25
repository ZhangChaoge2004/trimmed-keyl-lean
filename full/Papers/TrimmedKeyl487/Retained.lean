import Papers.TrimmedKeyl487.KeylOperator
import Papers.TrimmedKeyl487.MixedBound
import QIT.Util.Matrix

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

def retainedState (σ : CMatrix (ModelIndex h)) : CMatrix (ModelIndex (shortCols h K)) :=
  partialTraceB (cartan h K * σ * (cartan h K)ᴴ)

def cutEffect (M : CMatrix (ModelIndex (shortCols h K))) : CMatrix (ModelIndex h) :=
  (cartan h K)ᴴ * (M ⊗ₖ (1 : CMatrix (ModelIndex (longCols h K)))) * cartan h K

theorem retainedPositive {σ : CMatrix (ModelIndex h)} (hσ : σ.PosSemidef) :
    (retainedState h K σ).PosSemidef :=
  partialTraceB_posSemidef (hσ.mul_mul_conjTranspose_same _)

theorem retainedTrace (σ : CMatrix (ModelIndex h)) :
    (retainedState h K σ).trace = σ.trace := by
  rw [retainedState,partialTraceB_trace,trace_mul_cycle,cartanIso,Matrix.one_mul]

theorem cutEffectPositive {M : CMatrix (ModelIndex (shortCols h K))} (hm : M.PosSemidef) :
    (cutEffect h K M).PosSemidef :=
  (hm.kronecker Matrix.PosSemidef.one).conjTranspose_mul_mul_same _

theorem cutEffectOne : cutEffect h K 1 = 1 := by
  rw [cutEffect,one_kronecker_one,Matrix.mul_one,cartanIso]

theorem retainedPairing (σ : CMatrix (ModelIndex h)) (M : CMatrix (ModelIndex (shortCols h K))) :
    (retainedState h K σ * M).trace = (σ * cutEffect h K M).trace := by
  rw [retainedState,← trace_mul_kronecker_one_right_eq_partialTraceB,cutEffect]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (cartan h K)]
  simp only [Matrix.mul_assoc]
  rfl

def trimEffect (U : FlagUnitary d) := cutEffect h K (keylDensity (shortCols h K) U)

theorem trimEffectPositive (U : FlagUnitary d) : (trimEffect h K U).PosSemidef :=
  cutEffectPositive h K (keylPositive _ _)

theorem liftCompression {ι κ α : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (B : Matrix ι α ℂ) (X : CMatrix κ) :
    (B.submatrix e.symm id)ᴴ * X * B.submatrix e.symm id = Bᴴ * X.submatrix e e * B := by
  have he : X = (X.submatrix e e).submatrix e.symm e.symm := by
    ext i j
    simp
  calc
    _ = (B.submatrix e.symm id)ᴴ * (X.submatrix e e).submatrix e.symm e.symm *
        B.submatrix e.symm id := by rw [← he]
    _ = _ := by rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]

theorem cutCompression (P : CMatrix (FlagIndices (shortCols h K))) :
    cutEffect h K ((modelBasis (shortCols h K))ᴴ * P * modelBasis (shortCols h K)) =
      (modelBasis h)ᴴ * TKBounds.cartanLiftShort h (cutOrder h K) P * modelBasis h := by
  let Iₗ := (1 : CMatrix (FlagIndices (longCols h K)))
  have hd : (splitBasis h K)ᴴ * (P ⊗ₖ Iₗ) * splitBasis h K =
      ((modelBasis (shortCols h K))ᴴ * P * modelBasis (shortCols h K)) ⊗ₖ
        (1 : CMatrix (ModelIndex (longCols h K))) := by
    rw [splitBasis,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul]
    simp only [Iₗ,Matrix.mul_one,show (modelBasis (longCols h K))ᴴ * modelBasis (longCols h K) = 1
      from basisIso _]
  rw [cutEffect,← hd,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,cartanImage,
    ← Matrix.mul_assoc (cartan h K)ᴴ,← conjTranspose_mul,cartanImage,← Matrix.mul_assoc]
  exact liftCompression (cutIndex h K) (modelBasis h) (P ⊗ₖ Iₗ)

theorem trimCompression (U : FlagUnitary d) :
    trimEffect h K U =
      (Module.finrank ℂ (TKBounds.flagCyclicSpace (shortCols h K)) : ℂ) •
        ((modelBasis h)ᴴ * TKBounds.cartanLiftShort h (cutOrder h K)
          (TKBounds.normalizedFlagProjector (shortCols h K) U) * modelBasis h) := by
  rw [trimEffect,keylCompression,← cutCompression,cutEffect,cutEffect,smul_kronecker,
    Matrix.mul_smul,Matrix.smul_mul]

end
end TrimmedKeyl487
