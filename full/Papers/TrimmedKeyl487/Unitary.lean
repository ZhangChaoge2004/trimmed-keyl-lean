import Papers.TrimmedKeyl487.Envelope
import Mathlib.Topology.Instances.Matrix

open QIT QIT.TensorPower Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def UnitaryInvariant (L : Submodule ℂ (Word d n → ℂ)) : Prop :=
  ∀ U : CMatrix (Fin d), U ∈ unitary (CMatrix (Fin d)) → ∀ x ∈ L, tensorPowMatrix U n *ᵥ x ∈ L

theorem skewPreserves {L : Submodule ℂ (Word d n → ℂ)} (hu : UnitaryInvariant L)
    (B : CMatrix (Fin d)) (hb : Bᴴ = -B) : ∀ x ∈ L, copyGenerator B n *ᵥ x ∈ L := by
  apply imageInvariant L (generatorCompression _ _ (basisIso _) ?_)
  intro t
  rw [expCopyGenerator]
  have hs : (t • B)ᴴ = -(t • B) := by
    rw [conjTranspose_smul, star_trivial, hb, smul_neg]
  have he : exp (t • B) ∈ unitary (CMatrix (Fin d)) := by
    rw [Unitary.mem_iff]
    change (exp (t • B))ᴴ * exp (t • B) = 1 ∧ exp (t • B) * (exp (t • B))ᴴ = 1
    rw [← Matrix.exp_conjTranspose, hs,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • B)).neg_left,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • B)).neg_right,
      neg_add_cancel, add_neg_cancel, exp_zero]
    exact ⟨rfl, rfl⟩
  exact ⟨_,basisIntertwine _ _ (hu _ he)⟩

theorem skewSplit (X : CMatrix (Fin d)) :
    X = ((2 : ℂ)⁻¹) • ((X - Xᴴ) - Complex.I • (Complex.I • (X + Xᴴ))) := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  rw [show X - Xᴴ + (X + Xᴴ) = (2 : ℂ) • X by rw [two_smul]; abel]
  exact (inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0) X).symm

theorem unitaryGenPreserves {L : Submodule ℂ (Word d n → ℂ)} (hu : UnitaryInvariant L)
    (X : CMatrix (Fin d)) : ∀ x ∈ L, copyGenerator X n *ᵥ x ∈ L := by
  intro x hx
  have hb : (X - Xᴴ)ᴴ = -(X - Xᴴ) := by
    rw [conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
  have hc : (Complex.I • (X + Xᴴ))ᴴ = -(Complex.I • (X + Xᴴ)) := by
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm Xᴴ X,
      Complex.star_def, Complex.conj_I, neg_smul]
  rw [skewSplit X, genSMul, genSub, genSMul, smul_mulVec, sub_mulVec, smul_mulVec]
  exact L.smul_mem _ (L.sub_mem (skewPreserves hu _ hb x hx)
    (L.smul_mem _ (skewPreserves hu _ hc x hx)))

theorem unitaryInvariantIff {L : Submodule ℂ (Word d n → ℂ)} :
    UnitaryInvariant L ↔ TensorInvariant L := by
  constructor
  · intro h
    exact invariantIff.mp (fun i j => unitaryGenPreserves h (single i j 1))
  · intro h U _
    exact h U

def orbit (x : Word d n → ℂ) : Submodule ℂ (Word d n → ℂ) :=
  Submodule.span ℂ (Set.range (fun X : CMatrix (Fin d) => tensorPowMatrix X n *ᵥ x))

def uOrbit (x : Word d n → ℂ) : Submodule ℂ (Word d n → ℂ) :=
  Submodule.span ℂ (Set.range (fun U : unitary (CMatrix (Fin d)) => tensorPowMatrix U.val n *ᵥ x))

theorem orbitVector (x : Word d n → ℂ) (X : CMatrix (Fin d)) :
    tensorPowMatrix X n *ᵥ x ∈ orbit x := Submodule.subset_span (Set.mem_range_self _)

theorem uOrbitVector (x : Word d n → ℂ) (X : unitary (CMatrix (Fin d))) :
    tensorPowMatrix X.val n *ᵥ x ∈ uOrbit x := Submodule.subset_span (Set.mem_range_self _)

theorem uOrbitSelf (x : Word d n → ℂ) : x ∈ uOrbit x := by
  have h := uOrbitVector x 1
  change tensorPowMatrix 1 n *ᵥ x ∈ uOrbit x at h
  rwa [tensorPowMatrix_one,one_mulVec] at h

theorem uOrbitPreserves (x : Word d n → ℂ) : UnitaryInvariant (uOrbit x) := by
  intro U hu y hy
  unfold uOrbit at hy
  induction hy using Submodule.span_induction with
  | mem y hm =>
    obtain ⟨V,rfl⟩ := hm
    rw [mulVec_mulVec, ← tensorPowMatrix_mul]
    exact uOrbitVector x ⟨U * V.val, mul_mem hu V.property⟩
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx

theorem orbitEq (x : Word d n → ℂ) : orbit x = uOrbit x := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨X,rfl⟩
    exact unitaryInvariantIff.mp (uOrbitPreserves x) X x (uOrbitSelf x)
  · apply Submodule.span_le.mpr
    rintro _ ⟨U,rfl⟩
    exact orbitVector x U.val

theorem orbitSelf (x : Word d n → ℂ) : x ∈ orbit x := (orbitEq x).symm ▸ uOrbitSelf x

theorem orbitPreserves (x : Word d n → ℂ) : TensorInvariant (orbit x) := by
  rw [orbitEq]
  exact unitaryInvariantIff.mp (uOrbitPreserves x)

theorem orbitMinimal {x : Word d n → ℂ} {L : Submodule ℂ (Word d n → ℂ)}
    (hi : TensorInvariant L) (hx : x ∈ L) : orbit x ≤ L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨X,rfl⟩
  exact hi X x hx

variable {k : ℕ}

def wordFlag (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n) (X : CMatrix (Fin d)) :
    Word d n → ℂ := flagAmplitude h X ∘ flagEquiv h e

theorem wordFlagAction (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n)
    (A X : CMatrix (Fin d)) :
    tensorPowMatrix A n *ᵥ wordFlag h e X = wordFlag h e (A * X) := by
  rw [copiesByColumn h e, submatrix_mulVec_equiv]
  have he : wordFlag h e X ∘ (flagEquiv h e).symm = flagAmplitude h X := by
    funext i
    simp [wordFlag]
  rw [he, tensorActionOnFlag]
  rfl

theorem wordFlagNonzero (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n) :
    wordFlag h e 1 ≠ 0 := by
  intro hz
  apply flagNonzero h
  funext i
  have he := congrFun hz ((flagEquiv h e).symm i)
  simpa [wordFlag] using he

def unitaryFlags (h : Fin k → Fin (d+1)) : Submodule ℂ (FlagIndices h → ℂ) :=
  Submodule.span ℂ (Set.range (fun U : unitary (CMatrix (Fin d)) => flagAmplitude h U.val))

theorem flagOrbitEq (h : Fin k → Fin (d+1)) : flagSpan h = unitaryFlags h := by
  let e := slotOrder h rfl
  let v := wordFlag h e 1
  have hmem (z : Word d (∑ b, (h b).val) → ℂ) (hz : z ∈ uOrbit v) :
      z ∘ (flagEquiv h e).symm ∈ unitaryFlags h := by
    unfold uOrbit at hz
    induction hz using Submodule.span_induction with
    | mem z hm =>
      obtain ⟨U,rfl⟩ := hm
      have ht : (tensorPowMatrix U.val _ *ᵥ v) ∘ (flagEquiv h e).symm = flagAmplitude h U.val := by
        unfold v
        rw [wordFlagAction,Matrix.mul_one]
        funext i
        simp [wordFlag]
      rw [ht]
      exact Submodule.subset_span (Set.mem_range_self U)
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx => exact Submodule.smul_mem _ a hx
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨X,rfl⟩
    have hv := orbitVector v X
    rw [orbitEq] at hv
    have hm := hmem _ hv
    unfold v at hm
    rw [wordFlagAction,Matrix.mul_one] at hm
    have he : wordFlag h e X ∘ (flagEquiv h e).symm = flagAmplitude h X := by
      funext i
      simp [wordFlag]
    rwa [he] at hm
  · apply Submodule.span_le.mpr
    rintro _ ⟨U,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self U.val)

end
end TrimmedKeyl487
