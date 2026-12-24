import Papers.TrimmedKeyl487.Cartan
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Fintype.Perm

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

abbrev FlagUnitary (d : ℕ) := unitary (CMatrix (Fin d))

/-- 完整有序张量坐标中，一列酉旗标的平方范数恰好为列高的阶乘。 -/
theorem columnFlagNorm {d h : ℕ} (hd : h ≤ d) (U : FlagUnitary d) :
    (∑ I : Fin h → Fin d, star (columnMinor hd U I) * columnMinor hd U I) =
      (h.factorial : ℂ) := by
  classical
  let e := Fin.castLE hd
  let s := fun σ : Equiv.Perm (Fin h) => ((σ.sign:ℤ):ℂ)
  let a := fun (σ : Equiv.Perm (Fin h)) (I : Fin h → Fin d) => ∏ j, U.val (I j) (e (σ j))
  have he (I : Fin h → Fin d) : columnMinor hd U I = ∑ σ, s σ*a σ I := by
    rw [columnMinor,← Matrix.det_transpose,Matrix.det_apply']
    rfl
  have hu : star U.val * U.val = 1 := (Unitary.mem_iff.mp U.property).1
  have hcol (i j : Fin h) : (∑ k : Fin d, star (U.val k (e i)) * U.val k (e j)) =
      if i=j then 1 else 0 := by
    have hh := congrFun (congrFun hu (e i)) (e j)
    simpa [Matrix.mul_apply,Matrix.one_apply,e] using hh
  have horth (σ π : Equiv.Perm (Fin h)) :
      (∑ I, star (a σ I) * a π I) = if σ=π then 1 else 0 := by
    simp only [a,star_prod,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j (k : Fin d) => star (U.val k (e (σ j))) * U.val k (e (π j)))]
    simp_rw [hcol]
    by_cases hp : σ=π
    · simp [hp]
    · have hne : ∃ j, σ j ≠ π j := by
        by_contra! hsame
        exact hp (Equiv.ext hsame)
      obtain ⟨j,hj⟩ := hne
      simp only [hp,↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hunit (σ : Equiv.Perm (Fin h)) : star (s σ)*s σ=1 := by
    rcases Int.units_eq_one_or σ.sign with hsign|hsign <;> simp [s,hsign]
  let term := fun (I : Fin h → Fin d) (σ π : Equiv.Perm (Fin h)) =>
    (star (s σ)*s π)*(star (a σ I)*a π I)
  have hr (I : Fin h → Fin d) : star (columnMinor hd U I)*columnMinor hd U I =
      ∑ σ, ∑ π, term I σ π := by
    rw [he]
    rw [star_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    simp only [term,star_mul]
    ring
  simp_rw [hr]
  rw [Finset.sum_comm (f:=fun I σ => ∑ π, term I σ π)]
  have hs (σ : Equiv.Perm (Fin h)) : (∑ I, ∑ π, term I σ π) = 1 := by
    rw [Finset.sum_comm]
    simp only [term,← Finset.mul_sum,horth]
    rw [Finset.sum_eq_single σ]
    · simpa only [↓reduceIte,mul_one] using hunit σ
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp [hs,Fintype.card_perm]

def flagNormFactor {d n : ℕ} (height : Fin n → Fin (d+1)) : ℕ :=
  ∏ b, (height b).val.factorial

/-- 所有列的平方范数相乘，给出任意图和任意酉群元素的常数。 -/
theorem highestFlagNorm {d n : ℕ} (height : Fin n → Fin (d+1)) (U : FlagUnitary d) :
    (∑ I : FlagIndices height, star (flagAmplitude height U I)*flagAmplitude height U I) =
      (flagNormFactor height : ℂ) := by
  simp only [flagAmplitude,star_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun b (J : Fin (height b).val → Fin d) =>
    star (columnMinor (Nat.le_of_lt_succ (height b).isLt) U J)*
      columnMinor (Nat.le_of_lt_succ (height b).isLt) U J)]
  rw [flagNormFactor,Nat.cast_prod]
  exact Finset.prod_congr rfl (fun b _ => columnFlagNorm _ U)

variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

theorem normFactorPositive : 0 < flagNormFactor h :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem cutNormFactor : flagNormFactor h =
    flagNormFactor (shortCols h K) * flagNormFactor (longCols h K) := by
  unfold flagNormFactor
  rw [← (cutOrder h K).prod_comp (fun b => (h b).val.factorial),Fintype.prod_sum_type]
  rfl

def unitScale : ℂ := ((Real.sqrt (flagNormFactor h) : ℝ) : ℂ)⁻¹

def unitFlag (U : FlagUnitary d) := unitScale h • modelFlag h U.val

theorem unitScaleSquare :
    star (unitScale h) * unitScale h = (flagNormFactor h : ℂ)⁻¹ := by
  rw [unitScale,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,
    ← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

theorem cutScale : unitScale h = unitScale (shortCols h K) * unitScale (longCols h K) := by
  unfold unitScale
  rw [cutNormFactor h K,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),Complex.ofReal_mul,mul_inv]

theorem unitFlagLength (U : FlagUnitary d) : star (unitFlag h U) ⬝ᵥ unitFlag h U = 1 := by
  have he : star (modelFlag h U.val) ⬝ᵥ modelFlag h U.val = (flagNormFactor h : ℂ) := by
    rw [modelFlag,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,
      mulVec_mulVec,flagResolution]
    exact highestFlagNorm h U
  rw [unitFlag,star_smul,smul_dotProduct,dotProduct_smul,he,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,unitScaleSquare,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (normFactorPositive h).ne')]

theorem unitFlagAction (U : FlagUnitary d) :
    modelAction h U.val *ᵥ unitFlag h 1 = unitFlag h U := by
  change modelAction h U.val *ᵥ (unitScale h • modelFlag h 1) = _
  rw [mulVec_smul,modelAction,modelFlag,← mulVec_mulVec, mulVec_mulVec (flagAmplitude h 1),
    flagResolution,← mulVec_mulVec,tensorActionOnFlag,Matrix.mul_one]
  rfl

theorem cartanUnitFlag (U : FlagUnitary d) :
    cartan h K *ᵥ unitFlag h U =
      pairVector (unitFlag (shortCols h K) U) (unitFlag (longCols h K) U) := by
  rw [unitFlag,mulVec_smul,cartanFlag,cutScale h K]
  funext p
  simp only [pairVector,unitFlag,Pi.smul_apply,smul_eq_mul]
  ring

end
end TrimmedKeyl487
