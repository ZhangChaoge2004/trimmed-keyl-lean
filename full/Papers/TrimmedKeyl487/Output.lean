import Papers.TrimmedKeyl487.TrimMoment

open QIT Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k N : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

theorem donationStar : IsSelfAdjoint (TKBounds.donationCoefficient h) := by
  funext i
  simp [TKBounds.donationEndpoints]

theorem staircaseZero (d : ℕ) : ∑ i : Fin d, ((d : ℂ)-1-2*i.val) = 0 := by
  let a := fun i : Fin d => (d : ℂ)-1-2*i.val
  have he (i : Fin d) : a (Fin.revPerm i) = -a i := by
    have hi : (Fin.revPerm i).val + i.val + 1 = d := by
      change d - (i.val+1) + i.val + 1 = d
      omega
    have hc : ((Fin.revPerm i).val : ℂ) + i.val + 1 = d := by exact_mod_cast hi
    unfold a
    linear_combination -2 * hc
  have hs := Equiv.sum_comp (Fin.revPerm (n:=d)) a
  simp only [he,Finset.sum_neg_distrib] at hs
  change ∑ i, a i = 0
  linear_combination -hs / 2

theorem donationSum : ∑ i, TKBounds.donationCoefficient h i = ((∑ b, (h b).val : ℕ) : ℂ) := by
  have he := TKBounds.sumClassAverage (TKBounds.rowsOfColumns h)
    (TKBounds.unaveragedCoefficient (TKBounds.rowsOfColumns h)) (fun _ => 1) (by intros; rfl)
  simp only [mul_one] at he
  rw [TKBounds.donationCoefficient,he,← boxesByRows,Nat.cast_sum]
  have hb (i : Fin d) : TKBounds.unaveragedCoefficient (TKBounds.rowsOfColumns h) i =
      (rowSize h i : ℂ) + ((d : ℂ)-1-2*i.val) := by
    change (rowSize h i : ℂ) + d - 1 - 2*i.val = _
    ring
  simp_rw [hb]
  rw [Finset.sum_add_distrib,staircaseZero,add_zero]

theorem donationEmpty (he : ∑ b, (h b).val = 0) : TKBounds.donationCoefficient h = 0 := by
  have hr : TKBounds.rowsOfColumns h = 0 := by
    funext i
    have hu := boxesByRows h
    rw [he] at hu
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hu i (Finset.mem_univ i)
  funext i
  rw [TKBounds.donationCoefficient,hr,TKBounds.classAverage]
  have hc : TKBounds.flagRowClass (0 : Fin d → ℕ) i = Finset.univ := by simp [TKBounds.flagRowClass]
  rw [hc]
  simp only [TKBounds.unaveragedCoefficient,Pi.zero_apply,Nat.cast_zero,zero_add,staircaseZero,zero_div]

def orbitOutput (U : FlagUnitary d) : CMatrix (Fin d) :=
  U.val * diagonal (TKBounds.donationCoefficient h) * U.valᴴ

theorem orbitOutputStar (U : FlagUnitary d) : (orbitOutput h U).IsHermitian := by
  rw [Matrix.IsHermitian,orbitOutput,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    (isHermitian_diagonal_of_self_adjoint _ (donationStar h)).eq,Matrix.mul_assoc]

theorem orbitOutputTrace (U : FlagUnitary d) :
    (orbitOutput h U).trace = ((∑ b, (h b).val : ℕ) : ℂ) := by
  have hu : U.valᴴ * U.val = 1 := (Unitary.mem_iff.mp U.property).1
  rw [orbitOutput,trace_mul_cycle,hu,Matrix.one_mul,trace_diagonal,donationSum]

theorem orbitOutputRead (U : FlagUnitary d) {A : CMatrix (Fin d)} (ha : A.IsHermitian) :
    (orbitOutput h U * A).trace = TKBounds.weightedFlagRead (TKBounds.donationCoefficient h) A U.val := by
  have hx : (U.valᴴ * A * U.val).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      ha.eq,Matrix.mul_assoc]
  rw [orbitOutput,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm U.val,Matrix.mul_assoc]
  simp only [TKBounds.weightedFlagRead,TKBounds.flagConjugate,Matrix.star_eq_conjTranspose,
    Matrix.trace,Matrix.diag_apply,diagonal_mul]
  apply Finset.sum_congr rfl
  intro i _
  have ht : (((U.valᴴ * A * U.val) i i).re : ℂ) = (U.valᴴ * A * U.val) i i :=
    Complex.conj_eq_iff_re.mp (hx.apply i i)
  rw [ht]

theorem orbitReadReal (U : FlagUnitary d) {A : CMatrix (Fin d)} (ha : A.IsHermitian) :
    (orbitOutput h U * A).trace.re = TKBounds.sectorRead h A U := by
  rw [orbitOutputRead h U ha]
  rfl

end
end TrimmedKeyl487
