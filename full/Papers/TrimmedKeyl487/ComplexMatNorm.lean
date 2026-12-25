import Mathlib.Analysis.CStarAlgebra.Matrix

open Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {I J 𝕜 : Type} [Fintype I] [Fintype J] [DecidableEq J] [RCLike 𝕜]

theorem mulVecSq (A : Matrix I J 𝕜) (x : J → 𝕜) :
    ∑ i, ‖(A *ᵥ x) i‖^2 ≤ ‖A‖^2 * ∑ j, ‖x j‖^2 := by
  have h := A.l2_opNorm_mulVec ((EuclideanSpace.equiv J 𝕜).symm x)
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hh
  exact hh

theorem opBoundSq (A : Matrix I J 𝕜) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x : J → 𝕜, ∑ i, ‖(A *ᵥ x) i‖^2 ≤ b^2 * ∑ j, ‖x j‖^2) :
    ‖A‖ ≤ b := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact h x

def complexMat (A : Matrix I J ℝ) : Matrix I J ℂ := A.map Complex.ofReal

theorem complexVectorSq (x : I → ℂ) :
    (∑ i, ‖x i‖^2) = (∑ i, ‖(x i).re‖^2) + ∑ i, ‖(x i).im‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Real.norm_eq_abs,sq_abs,
    Finset.sum_add_distrib]
  simp only [sq]

theorem complexMatNorm (A : Matrix I J ℝ) : ‖complexMat A‖ = ‖A‖ := by
  apply le_antisymm
  · refine opBoundSq _ (norm_nonneg _) fun x => ?_
    have hr : (fun i => ((complexMat A *ᵥ x) i).re) = A *ᵥ (fun j => (x j).re) := by
      ext
      simp [complexMat,Matrix.mulVec,dotProduct,Complex.re_sum]
    have hi : (fun i => ((complexMat A *ᵥ x) i).im) = A *ᵥ (fun j => (x j).im) := by
      ext
      simp [complexMat,Matrix.mulVec,dotProduct,Complex.im_sum]
    rw [complexVectorSq,complexVectorSq x,mul_add]
    simp only [congrFun hr,congrFun hi]
    exact add_le_add (mulVecSq A _) (mulVecSq A _)
  · refine opBoundSq _ (norm_nonneg _) fun x => ?_
    have h := mulVecSq (complexMat A) (fun j => (x j:ℂ))
    have he (i : I) : (complexMat A *ᵥ (fun j => (x j:ℂ))) i = (↑((A *ᵥ x) i) : ℂ) := by
      simp [complexMat,Matrix.mulVec,dotProduct,Complex.ofReal_sum]
    simpa only [he,Complex.norm_real] using h

end
end TrimmedKeyl487
