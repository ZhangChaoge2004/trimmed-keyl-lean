import Papers.TrimmedKeyl487.Generators
import Papers.TrimmedKeyl487.Model
import Papers.TrimmedKeyl487.Compression
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas

open QIT QIT.TensorPower Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator

namespace TrimmedKeyl487
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem linearCoordinates (f : CMatrix κ →ₗ[ℂ] ℂ) (Y : CMatrix κ) :
    f Y = ∑ i, ∑ j, Y i j * f (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single Y]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he := f.map_smul (Y i j) (single i j 1)
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using he

omit [DecidableEq ι] in
theorem analyticEntry (i j : ι) :
    AnalyticOnNhd ℂ (fun X : CMatrix ι => X i j) Set.univ := by
  let F : CMatrix ι →ₗ[ℂ] ℂ :=
    { toFun := fun X => X i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact (F.toContinuousLinearMap).analyticOnNhd _

theorem analyticCopies (n : ℕ) (f : CMatrix (TensorPower ι n) →ₗ[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun X : CMatrix ι => f (tensorPowMatrix X n)) Set.univ := by
  let p (i j : TensorPower ι n) (s : Fin n) (X : CMatrix ι) :=
    X (tensorPowerEquiv n i s) (tensorPowerEquiv n j s)
  let g (i j : TensorPower ι n) (X : CMatrix ι) :=
    (∏ s, p i j s) X * f (single i j 1)
  have h : (fun X : CMatrix ι => f (tensorPowMatrix X n)) = ∑ i, ∑ j, g i j := by
    funext X
    simp only [linearCoordinates f (tensorPowMatrix X n), copiesEntry, g, p,
      Finset.sum_apply, Finset.prod_apply]
  rw [h]
  apply Finset.analyticOnNhd_sum
  intro i _
  apply Finset.analyticOnNhd_sum
  intro j _
  exact (Finset.analyticOnNhd_prod _ (f := p i j) (fun _ _ => analyticEntry _ _)).mul
    analyticOnNhd_const

theorem expNearOne :
    ∀ᶠ Y : CMatrix ι in 𝓝 1, ∃ X : CMatrix ι, exp X = Y := by
  have h : HasStrictFDerivAt exp
      (ContinuousLinearEquiv.refl ℂ (CMatrix ι) : CMatrix ι →L[ℂ] CMatrix ι) 0 :=
    hasStrictFDerivAt_exp_zero
  have near := h.map_nhds_eq_of_equiv
  rw [exp_zero] at near
  apply Filter.Eventually.filter_mono near.ge
  rw [Filter.eventually_map]
  exact Filter.Eventually.of_forall fun X => ⟨X,rfl⟩

theorem allCopiesOfExp {n : ℕ} (L : Submodule ℂ (CMatrix (TensorPower ι n)))
    (he : ∀ X : CMatrix ι, tensorPowMatrix (exp X) n ∈ L) (Y : CMatrix ι) :
    tensorPowMatrix Y n ∈ L := by
  by_contra hn
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hg : (fun X : CMatrix ι => f (tensorPowMatrix X n)) =ᶠ[𝓝 1] (fun _ => 0) := by
    filter_upwards [expNearOne (ι := ι)] with Z hZ
    obtain ⟨X,rfl⟩ := hZ
    have hm : f (tensorPowMatrix (exp X) n) ∈ L.map f := ⟨_,he X,rfl⟩
    rw [hz, Submodule.mem_bot] at hm
    exact hm
  exact hf (congrFun ((analyticCopies n f).eq_of_eventuallyEq analyticOnNhd_const hg) Y)

section


variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem basisRange (L : Submodule ℂ (ι → ℂ)) (v : Fin (dimPart L) → ℂ) :
    basisMatrix L *ᵥ v ∈ L := by
  have he : basisMatrix L *ᵥ v = ∑ j, v j • (basisMatrix L).col j := by
    funext i
    rw [Finset.sum_apply]
    change ∑ j, basisMatrix L i j * v j = _
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  rw [he]
  exact Submodule.sum_mem _ (fun j _ => L.smul_mem _ (basisCol L j))

theorem imageInvariant (L : Submodule ℂ (ι → ℂ)) {D : CMatrix ι}
    {B : CMatrix (Fin (dimPart L))} (hd : D * basisMatrix L = basisMatrix L * B) :
    ∀ x ∈ L, D *ᵥ x ∈ L := by
  intro x hx
  rw [← basisResolves L hx, ← mulVec_mulVec, mulVec_mulVec _ D, hd, ← mulVec_mulVec]
  exact basisRange L _

variable {d n : ℕ}
def TensorInvariant (L : Submodule ℂ (Word d n → ℂ)) : Prop :=
  ∀ X : CMatrix (Fin d), ∀ x ∈ L, tensorPowMatrix X n *ᵥ x ∈ L

theorem tensorGenInvariant {L : Submodule ℂ (Word d n → ℂ)} (hi : TensorInvariant L)
    (X : CMatrix (Fin d)) : ∀ x ∈ L, copyGenerator X n *ᵥ x ∈ L := by
  apply imageInvariant L (generatorCompression _ _ (basisIso _) ?_)
  intro t
  rw [expCopyGenerator]
  exact ⟨_,basisIntertwine _ _ (hi _)⟩

theorem tensorHighest {L : Submodule ℂ (Word d n → ℂ)} (hi : TensorInvariant L)
    (hn : L ≠ ⊥) :
    ∃ lam : Fin d → ℕ, Antitone lam ∧ ∑ i, lam i = n ∧ ∃ x ∈ L, x ≠ 0 ∧ Highest lam x := by
  obtain ⟨lam,x,hx,hne,hh⟩ := highestExists (L := L)
    (fun i j => tensorGenInvariant hi (single i j 1)) hn
  exact ⟨lam, highestAntitone hne hh, highestSize hne hh, x,hx,hne,hh⟩

end

end
end TrimmedKeyl487
