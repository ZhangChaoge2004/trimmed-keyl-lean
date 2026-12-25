import Papers.TrimmedKeyl487.LevelFrame
import Papers.TrimmedKeyl487.MatrixKet

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ}

def excitedCoeff (x : SignWord m s) (p : ExcitedIndex m s) : ℂ :=
  (Real.sqrt s : ℂ)⁻¹ * ↑(signMat x p.1 p.2)

theorem excitedUnit (hm : 0 < m) (hs : 0 < s) (x : SignWord m s) :
    (∑ p, star (excitedCoeff x p) * excitedCoeff x p) = 1 := by
  let W := (Real.sqrt s)⁻¹ • complexMat (signMat x)
  have he : matrixVec W = excitedCoeff x := by
    funext p
    simp only [matrixVec,W,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,complexMat,
      Matrix.map_apply,excitedCoeff]
  have hh := matrixVecTrace W
  rw [he,rankOneMatrix_trace,dotProduct_comm,trace_mul_comm] at hh
  change star (excitedCoeff x) ⬝ᵥ excitedCoeff x = 1
  refine hh.trans ?_
  unfold W
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
    trace_smul,complexGramTrace,signSelf hm,smul_smul,← mul_inv,← sq,
    Real.sq_sqrt (by positivity),Complex.real_smul,← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity),Complex.ofReal_one]

def excitedFrame (m s : ℕ) : Matrix (BookSpace m s) (ExcitedIndex m s) ℂ :=
  (levelFrame m s).submatrix (Equiv.refl _) some

theorem excitedFrameIso (m : ℕ) (hs : 0 < s) :
    (excitedFrame m s)ᴴ * excitedFrame m s = 1 := by
  rw [excitedFrame,conjTranspose_submatrix,submatrix_mul_equiv,levelFrameIso m hs]
  exact Matrix.submatrix_one _ (fun _ _ h => Option.some.inj h)

theorem excitedFrameRank (m : ℕ) (hs : 0 < s) :
    (excitedFrame m s).rank = m*s := by
  rw [← rank_conjTranspose_mul_self _,excitedFrameIso m hs,rank_one,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

end
end TrimmedKeyl487
