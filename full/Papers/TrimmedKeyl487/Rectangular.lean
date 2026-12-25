import Papers.TrimmedKeyl487.Grid

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section

variable {k d b r : ℕ} {g : Fin k → ℕ}

abbrev GridModel (h : ∀ p, g p ≤ d) := ModelIndex (fitHeight g h)

abbrev gridBasis (h : ∀ p, g p ≤ d) := modelBasis (fitHeight g h)

def rectAction (hd : ∀ p, g p ≤ d) (hb : ∀ p, g p ≤ b) (A : Matrix (Fin d) (Fin b) ℂ) :
    Matrix (GridModel hd) (GridModel hb) ℂ :=
  (gridBasis hd)ᴴ * gridMatrix g A * gridBasis hb

theorem rectIntertwine (hd : ∀ p, g p ≤ d) (hb : ∀ p, g p ≤ b) (A : Matrix (Fin d) (Fin b) ℂ) :
    gridMatrix g A * gridBasis hb = gridBasis hd * rectAction hd hb A := by
  unfold rectAction
  rw [Matrix.mul_assoc (gridBasis hd)ᴴ,← Matrix.mul_assoc]
  ext i j
  have he := basisResolves _ (gridPreserves hd hb A (basisCol _ j))
  rw [← mulVec_single_one,mulVec_mulVec _ (gridMatrix g A),mulVec_mulVec,
    mulVec_single_one,mulVec_single_one] at he
  exact congrFun he.symm i

theorem rectProduct (hd : ∀ p, g p ≤ d) (hb : ∀ p, g p ≤ b) (hr : ∀ p, g p ≤ r)
    (A : Matrix (Fin d) (Fin b) ℂ) (B : Matrix (Fin b) (Fin r) ℂ) :
    rectAction hd hr (A * B) = rectAction hd hb A * rectAction hb hr B := by
  change (gridBasis hd)ᴴ * gridMatrix g (A * B) * gridBasis hr = _
  rw [gridProduct,← Matrix.mul_assoc,Matrix.mul_assoc _ (gridMatrix g B),
    rectIntertwine hb hr B,← Matrix.mul_assoc]
  rfl

theorem rectAdjoint (hd : ∀ p, g p ≤ d) (hb : ∀ p, g p ≤ b) (A : Matrix (Fin d) (Fin b) ℂ) :
    rectAction hb hd Aᴴ = (rectAction hd hb A)ᴴ := by
  unfold rectAction
  rw [gridStar,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem rectSquare (hd : ∀ p, g p ≤ d) (X : CMatrix (Fin d)) :
    rectAction hd hd X = modelAction (fitHeight g hd) X := rfl

theorem rectIdentity (hd : ∀ p, g p ≤ d) : rectAction hd hd 1 = 1 :=
  modelOne (fitHeight g hd)

theorem rectIsometry (hd : ∀ p, g p ≤ d) (hb : ∀ p, g p ≤ b)
    {J : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) :
    (rectAction hd hb J)ᴴ * rectAction hd hb J = 1 := by
  rw [← rectAdjoint,← rectProduct,hj,rectIdentity]

theorem rectProjector (hd : ∀ p, g p ≤ d) (hb : ∀ p, g p ≤ b)
    (J : Matrix (Fin d) (Fin b) ℂ) :
    modelAction (fitHeight g hd) (J * Jᴴ) =
      rectAction hd hb J * (rectAction hd hb J)ᴴ := by
  rw [← rectSquare,rectProduct hd hb hd,rectAdjoint]

theorem rectConjugate (hd : ∀ p, g p ≤ d) (hb : ∀ p, g p ≤ b)
    (J : Matrix (Fin d) (Fin b) ℂ) (X : CMatrix (Fin b)) :
    modelAction (fitHeight g hd) (J * X * Jᴴ) =
      rectAction hd hb J * modelAction (fitHeight g hb) X * (rectAction hd hb J)ᴴ := by
  rw [← rectSquare,rectProduct hd hb hd,rectProduct hd hb hb,rectAdjoint,rectSquare hb]

theorem rectTrace (hd : ∀ p, g p ≤ d) (hb : ∀ p, g p ≤ b)
    {J : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) :
    (modelAction (fitHeight g hd) (J * Jᴴ)).trace = (Fintype.card (GridModel hb) : ℂ) := by
  rw [rectProjector hd hb,trace_mul_comm,rectIsometry hd hb hj,trace_one]

theorem rectImage (hd : ∀ p, g p ≤ d) (hb : ∀ p, g p ≤ b)
    {J : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) :
    LinearMap.range (modelAction (fitHeight g hd) (J * Jᴴ)).mulVecLin =
      LinearMap.range (rectAction hd hb J).mulVecLin := by
  rw [rectProjector hd hb]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨(rectAction hd hb J)ᴴ *ᵥ y,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]
  · rintro ⟨y,rfl⟩
    refine ⟨rectAction hd hb J *ᵥ y,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,Matrix.mul_assoc,
      rectIsometry hd hb hj,Matrix.mul_one]

end
end TrimmedKeyl487
