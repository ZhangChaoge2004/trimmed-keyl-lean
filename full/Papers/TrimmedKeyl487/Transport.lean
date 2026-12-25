import Papers.TrimmedKeyl487.Orbit

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

theorem genProductStar (n : ℕ) (l : UnitsList d) : (genProduct n l)ᴴ ∈ envelope d n := by
  induction l with
  | nil => rw [genProduct,conjTranspose_one]; exact productMem n []
  | cons a l ih =>
    obtain ⟨i,j⟩ := a
    rw [genProduct,conjTranspose_mul,genUnitStar]
    exact envelopeMul ih (unitProductMem _ _ _)

theorem envelopeStar {A : CMatrix (Word d n)} (h : A ∈ envelope d n) :
    Aᴴ ∈ envelope d n := by
  unfold envelope at h
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨l,rfl⟩ := h
    exact genProductStar n l
  | zero => rw [conjTranspose_zero]; exact Submodule.zero_mem _
  | add A B _ _ ha hb => rw [conjTranspose_add]; exact Submodule.add_mem _ ha hb
  | smul a A _ ha => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ ha

theorem envelopePreserves {L : Submodule ℂ (Word d n → ℂ)} (hi : TensorInvariant L)
    {A : CMatrix (Word d n)} (ha : A ∈ envelope d n) {x : Word d n → ℂ} (hx : x ∈ L) :
    A *ᵥ x ∈ L := by
  unfold envelope at ha
  induction ha using Submodule.span_induction with
  | mem A h =>
    obtain ⟨l,rfl⟩ := h
    exact genProductPreserves (invariantIff.mpr hi) l hx
  | zero => rw [zero_mulVec]; exact L.zero_mem
  | add A B _ _ ha hb => rw [add_mulVec]; exact L.add_mem ha hb
  | smul a A _ ha => rw [smul_mulVec]; exact L.smul_mem _ ha

theorem orbitCharacterization {x y : Word d n → ℂ} :
    y ∈ orbit x ↔ ∃ A ∈ envelope d n, A *ᵥ x = y := by
  constructor
  · intro h
    unfold orbit at h
    induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨X,rfl⟩ := h
      exact ⟨_,tensorMem X n,rfl⟩
    | zero => exact ⟨0,Submodule.zero_mem _,zero_mulVec x⟩
    | add a b _ _ ha hb =>
      obtain ⟨A,hA,rfl⟩ := ha
      obtain ⟨B,hB,rfl⟩ := hb
      exact ⟨A+B,Submodule.add_mem _ hA hB,add_mulVec A B x⟩
    | smul c a _ ha =>
      obtain ⟨A,hA,rfl⟩ := ha
      exact ⟨c • A,Submodule.smul_mem _ _ hA,smul_mulVec c A x⟩
  · rintro ⟨A,hA,rfl⟩
    exact envelopePreserves (orbitPreserves x) hA (orbitSelf x)

theorem envelopeScalar (d n : ℕ) (lam : Fin d → ℕ) :
    envelope d n ≤ scalarTest n lam := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact productsScalar n lam l

variable {lam : Fin d → ℕ} {x y : Word d n → ℂ}

theorem equalGram (hx : Highest lam x) (hy : Highest lam y)
    (he : star x ⬝ᵥ x = star y ⬝ᵥ y)
    {A B : CMatrix (Word d n)} (ha : A ∈ envelope d n) (hb : B ∈ envelope d n) :
    star (A *ᵥ x) ⬝ᵥ (B *ᵥ x) = star (A *ᵥ y) ⬝ᵥ (B *ᵥ y) := by
  obtain ⟨c,hc⟩ := envelopeScalar d n lam (envelopeMul (envelopeStar ha) hb)
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hc x x lam hx hx,
    star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hc y y lam hy hy, he]

theorem transferZero (hx : Highest lam x) (hy : Highest lam y)
    (he : star x ⬝ᵥ x = star y ⬝ᵥ y)
    {A : CMatrix (Word d n)} (ha : A ∈ envelope d n) (hz : A *ᵥ x = 0) :
    A *ᵥ y = 0 := by
  apply dotProduct_star_self_eq_zero.mp
  rw [← equalGram hx hy he ha ha, hz, dotProduct_zero]

variable {κ : Type} [Fintype κ]

def matrixOrbit (F : κ → CMatrix (Word d n)) (u : Word d n → ℂ) : Matrix (Word d n) κ ℂ :=
  fun i j => (F j *ᵥ u) i

omit [Fintype κ] in
theorem matrixOrbitGram (hx : Highest lam x) (hy : Highest lam y)
    (he : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (F : κ → CMatrix (Word d n)) (hf : ∀ j, F j ∈ envelope d n) :
    (matrixOrbit F x)ᴴ * matrixOrbit F x = (matrixOrbit F y)ᴴ * matrixOrbit F y := by
  ext i j
  exact equalGram hx hy he (hf i) (hf j)

theorem matrixOrbitRel (F : κ → CMatrix (Word d n)) (X : CMatrix (Word d n))
    (B : CMatrix κ) (j : κ) (u : Word d n → ℂ) :
    (X * F j - ∑ k, B k j • F k) *ᵥ u = (X * matrixOrbit F u - matrixOrbit F u * B).col j := by
  rw [sub_mulVec, ← mulVec_mulVec, sum_mulVec]
  funext i
  change (X * matrixOrbit F u) i j - (∑ k, (B k j • F k) *ᵥ u) i =
    (X * matrixOrbit F u) i j - (matrixOrbit F u * B) i j
  rw [Finset.sum_apply]
  congr 1
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem matrixOrbitIntertwine (hx : Highest lam x) (hy : Highest lam y)
    (he : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (F : κ → CMatrix (Word d n)) (hf : ∀ j, F j ∈ envelope d n)
    (X : CMatrix (Fin d)) (B : CMatrix κ)
    (hr : tensorPowMatrix X n * matrixOrbit F x = matrixOrbit F x * B) :
    tensorPowMatrix X n * matrixOrbit F y = matrixOrbit F y * B := by
  apply sub_eq_zero.mp
  ext i j
  have hm : tensorPowMatrix X n * F j - ∑ k, B k j • F k ∈ envelope d n :=
    (envelope d n).sub_mem (envelopeMul (tensorMem _ _) (hf j))
      ((envelope d n).sum_mem fun k _ => (envelope d n).smul_mem _ (hf k))
  have hz : (tensorPowMatrix X n * F j - ∑ k, B k j • F k) *ᵥ x = 0 := by
    rw [matrixOrbitRel, hr, sub_self]
    rfl
  have hyz := transferZero hx hy he hm hz
  rw [matrixOrbitRel] at hyz
  exact congrFun hyz i

theorem transferEmbedding [DecidableEq κ] (hx : Highest lam x) (hy : Highest lam y)
    (he : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (W : Matrix (Word d n) κ ℂ) (D : CMatrix (Fin d) → CMatrix κ)
    (hw : ∀ j, W.col j ∈ orbit x) (hi : Wᴴ * W = 1)
    (ht : ∀ X, tensorPowMatrix X n * W = W * D X) :
    ∃ V : Matrix (Word d n) κ ℂ, (∀ j, V.col j ∈ orbit y) ∧ Vᴴ * V = 1 ∧
      ∀ X, tensorPowMatrix X n * V = V * D X := by
  have hm (j : κ) := orbitCharacterization.mp (hw j)
  choose F hf heq using hm
  have hW : matrixOrbit F x = W := by
    ext i j
    exact congrFun (heq j) i
  refine ⟨matrixOrbit F y,fun j => orbitCharacterization.mpr ⟨F j,hf j,rfl⟩,?_,?_⟩
  · rw [← matrixOrbitGram hx hy he F hf,hW,hi]
  · intro X
    exact matrixOrbitIntertwine hx hy he F hf X (D X) (by rw [hW,ht])

def magnitude {ι : Type} [Fintype ι] (v : ι → ℂ) : ℂ := Real.sqrt (star v ⬝ᵥ v).re

theorem magnitudeSquare {ι : Type} [Fintype ι] (v : ι → ℂ) :
    star (magnitude v) * magnitude v = star v ⬝ᵥ v := by
  have h := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)
  unfold magnitude
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two,
    Real.sq_sqrt h.1]
  apply Complex.ext
  · simp
  · simp [h.2]

theorem magnitudeNonzero {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    magnitude v ≠ 0 := by
  intro hz
  apply hv
  apply dotProduct_star_self_eq_zero.mp
  rw [← magnitudeSquare,hz,mul_zero]

theorem matchLength (x y : Word d n → ℂ) (hy : star y ⬝ᵥ y = 1) :
    star x ⬝ᵥ x = star (magnitude x • y) ⬝ᵥ (magnitude x • y) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, hy, smul_eq_mul, smul_eq_mul,
    mul_one, magnitudeSquare]

theorem orbitScale (x : Word d n → ℂ) (a : ℂ) (ha : a ≠ 0) : orbit (a • x) = orbit x := by
  apply le_antisymm
  · exact orbitMinimal (orbitPreserves x) ((orbit x).smul_mem a (orbitSelf x))
  · apply orbitMinimal (orbitPreserves _)
    have h := (orbit (a • x)).smul_mem a⁻¹ (orbitSelf (a • x))
    rwa [inv_smul_smul₀ ha] at h

end
end TrimmedKeyl487
