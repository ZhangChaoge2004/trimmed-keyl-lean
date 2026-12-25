import Papers.TrimmedKeyl487.Alternating

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

theorem weightByPlaces : ∀ (n : ℕ) (w : Word d n) (i : Fin d),
    weight n w i = ∑ p, if i = tensorPowerEquiv n w p then 1 else 0
  | 0, _, _ => by simp [weight]
  | n+1, w, i => by
    rw [Fin.sum_univ_succ,weight,weightByPlaces n w.2 i]
    rfl

theorem weightPermuted (σ : Equiv.Perm (Fin n)) (w : Word d n) :
    weight n (permEquiv n σ w) = weight n w := by
  funext i
  rw [weightByPlaces,weightByPlaces,tensorPowerEquiv_permEquiv]
  exact Equiv.sum_comp σ⁻¹ (fun p => if i = tensorPowerEquiv n w p then (1:ℕ) else 0)

theorem placeWeight {lam : Fin d → ℕ} {x : Word d n → ℂ}
    (hw : WeightVector lam x) (σ : Equiv.Perm (Fin n)) :
    WeightVector lam (placeAction d σ *ᵥ x) := by
  rw [placeAction,permutationMatrix_mulVec]
  apply weightSupport.mpr
  intro w hn
  exact (weightPermuted σ⁻¹ w).symm.trans (weightSupport.mp hw _ hn)

theorem placeAlternating {h : Fin n → Fin (d+1)} {e : Slots h ≃ Fin n} {x : Word d n → ℂ}
    (ha : AlternatingColumns e x) (σ : Equiv.Perm (Fin n)) :
    AlternatingColumns (e.trans σ) (placeAction d σ *ᵥ x) := by
  intro b i j hn
  have he (p q : Fin n) :
      Equiv.swap (σ p) (σ q) * σ = σ * Equiv.swap p q := by
    ext r
    simp [Equiv.Perm.mul_apply,Equiv.swap_apply_def,apply_ite σ]
  simp only [Equiv.trans_apply,mulVec_mulVec,← placeMul,he]
  rw [placeMul,← mulVec_mulVec,ha b i j hn,mulVec_neg]

end
end TrimmedKeyl487
