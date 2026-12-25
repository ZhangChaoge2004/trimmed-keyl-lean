import Papers.TrimmedKeyl487.SignMatrix

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator BigOperators
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ}

def signWeights (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin s)) :
    Fin m × Fin s → ℝ :=
  fun i => u i.1 * w i.2 / Real.sqrt m

theorem weightSq {u : EuclideanSpace ℝ (Fin m)} {w : EuclideanSpace ℝ (Fin s)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    (∑ i, (signWeights u w i)^2) = 1 / (m:ℝ) := by
  simp only [Fintype.sum_prod_type,signWeights,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg m)]
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq,hu,hw,
    one_pow,mul_one]

theorem signBilinear (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin s))
    (x : SignWord m s) :
    ⟪u,toEuclideanLin (signMat x) w⟫ = signSum (signWeights u w) x := by
  change (signMat x *ᵥ ⇑w) ⬝ᵥ star ⇑u = _
  simp only [signSum,signWeights,signMat,Fintype.sum_prod_type,Matrix.mulVec,dotProduct,
    Pi.star_apply,star_trivial,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem signBilinearMGF {u : EuclideanSpace ℝ (Fin m)} {w : EuclideanSpace ℝ (Fin s)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (t : ℝ) :
    (𝔼 x : SignWord m s, Real.exp (t * ⟪u,toEuclideanLin (signMat x) w⟫)) ≤
      Real.exp (t^2*(1/(m:ℝ))/2) := by
  simp_rw [signBilinear]
  simpa only [weightSq hu hw] using signMGF (signWeights u w) t

theorem signBilinearTail (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin m)} {w : EuclideanSpace ℝ (Fin s)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    finiteChance (fun x : SignWord m s => 5 < |⟪u,toEuclideanLin (signMat x) w⟫|) ≤
      2 * Real.exp (-25*m/2) := by
  simp_rw [signBilinear]
  have h := signTwoTails (signWeights u w) 5 (show 0 ≤ 5*(m:ℝ) by positivity)
  rw [weightSq hu hw] at h
  refine h.trans_eq ?_
  congr 2
  field_simp
  ring

end
end TrimmedKeyl487
