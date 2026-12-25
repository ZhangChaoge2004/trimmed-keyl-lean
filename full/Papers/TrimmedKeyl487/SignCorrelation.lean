import Papers.TrimmedKeyl487.SignBilinear

open scoped BigOperators
open Matrix
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {m s : ℕ}

def matchBits (x : I → Bool) : (I → Bool) ≃ (I → Bool) where
  toFun y i := if x i then y i else !(y i)
  invFun y i := if x i then y i else !(y i)
  left_inv y := by funext i; cases h : x i <;> simp [h]
  right_inv y := by funext i; cases h : x i <;> simp [h]

omit [Fintype I] [DecidableEq I] in
theorem matchSigns (x y : I → Bool) (i : I) :
    signBit ((matchBits x y) i) = signBit (x i) * signBit (y i) := by
  change signBit (if x i then y i else !(y i)) = _
  cases h : x i <;> cases g : y i <;> norm_num [signBit]

theorem uniformSigns (x : I → Bool) (f : I → ℝ → ℝ) :
    (𝔼 y : I → Bool, ∏ i, f i (signBit (x i)*signBit (y i))) =
      ∏ i, (f i 1 + f i (-1))/2 := by
  simp_rw [← matchSigns]
  refine (Fintype.expect_equiv (matchBits x) _ (fun y => ∏ i, f i (signBit (y i)))
    (fun _ => rfl)).trans ?_
  rw [uniformProduct (fun i b => f i (signBit b))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  simp [signBit]

theorem signAverage (x y : SignWord m s) :
    ((signMat x)ᵀ * signMat y).trace / (s:ℝ) =
      (∑ i, signBit ((matchBits x y) i)) / ↑(m*s) := by
  simp only [signTrace,matchSigns,Nat.cast_mul,div_eq_mul_inv,mul_inv,mul_assoc]

theorem independentTraceTail (hm : 0 < m) (hs : 0 < s) :
    finiteChance (fun p : SignWord m s × SignWord m s =>
      (1/2:ℝ) < ((signMat p.1)ᵀ * signMat p.2).trace / (s:ℝ)) ≤
      Real.exp (-(↑(m*s):ℝ)/8) := by
  unfold finiteChance
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact Finset.expect_le Finset.univ_nonempty fun x _ => signTraceTail hm hs x

end
end TrimmedKeyl487
