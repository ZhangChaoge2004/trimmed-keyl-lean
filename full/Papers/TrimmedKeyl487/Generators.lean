import Papers.TrimmedKeyl487.Tensor
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Abel

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

variable {ι : Type} [DecidableEq ι]

theorem genZero : ∀ n, copyGenerator (0 : CMatrix ι) n = 0
  | 0 => rfl
  | n + 1 => by rw [copyGenerator, genZero n, zero_kronecker, kronecker_zero, add_zero]; rfl

theorem genAdd (A B : CMatrix ι) : ∀ n,
    copyGenerator (A + B) n = copyGenerator A n + copyGenerator B n
  | 0 => by simp [copyGenerator]
  | n + 1 => by
    rw [copyGenerator, copyGenerator, copyGenerator, genAdd A B n, add_kronecker, kronecker_add]
    abel

theorem genSMul (a : ℂ) (A : CMatrix ι) : ∀ n,
    copyGenerator (a • A) n = a • copyGenerator A n
  | 0 => by simp [copyGenerator]
  | n + 1 => by
    rw [copyGenerator, copyGenerator, genSMul a A n, smul_kronecker, kronecker_smul]
    exact (smul_add a _ _).symm

theorem genSub (A B : CMatrix ι) (n : ℕ) :
    copyGenerator (A - B) n = copyGenerator A n - copyGenerator B n := by
  rw [eq_sub_iff_add_eq, ← genAdd, sub_add_cancel]

theorem genStar (A : CMatrix ι) : ∀ n,
    copyGenerator Aᴴ n = (copyGenerator A n)ᴴ
  | 0 => by simp [copyGenerator]
  | n + 1 => by
    change Aᴴ ⊗ₖ (1 : CMatrix (TensorPower ι n)) + (1 : CMatrix ι) ⊗ₖ copyGenerator Aᴴ n =
      (A ⊗ₖ (1 : CMatrix (TensorPower ι n)) + (1 : CMatrix ι) ⊗ₖ copyGenerator A n)ᴴ
    rw [genStar A n, conjTranspose_add,
      conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one]

variable [Fintype ι]

theorem genBracket (A B : CMatrix ι) : ∀ n,
    copyGenerator A n * copyGenerator B n - copyGenerator B n * copyGenerator A n =
      copyGenerator (A * B - B * A) n
  | 0 => by simp [copyGenerator]
  | n + 1 => by
    let I : CMatrix ι := 1
    let J : CMatrix (TensorPower ι n) := 1
    rw [genSub]
    change (A ⊗ₖ J + I ⊗ₖ copyGenerator A n) * (B ⊗ₖ J + I ⊗ₖ copyGenerator B n) -
      (B ⊗ₖ J + I ⊗ₖ copyGenerator B n) * (A ⊗ₖ J + I ⊗ₖ copyGenerator A n) =
      ((A * B) ⊗ₖ J + I ⊗ₖ copyGenerator (A * B) n) - ((B * A) ⊗ₖ J + I ⊗ₖ copyGenerator (B * A) n)
    dsimp only [I,J]
    simp only [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have eqn := genBracket A B n
    rw [genSub] at eqn
    have he : copyGenerator A n * copyGenerator B n + copyGenerator (B * A) n =
        copyGenerator (A * B) n + copyGenerator B n * copyGenerator A n := by
      exact sub_eq_sub_iff_add_eq_add.mp eqn
    have ht := congrArg (fun X => (1 : CMatrix ι) ⊗ₖ X) he
    simp only [kronecker_add] at ht
    rw [← sub_eq_sub_iff_add_eq_add] at ht
    calc
      _ = (A * B) ⊗ₖ (1 : CMatrix (TensorPower ι n)) - (B * A) ⊗ₖ (1 : CMatrix (TensorPower ι n)) +
          ((1 : CMatrix ι) ⊗ₖ (copyGenerator A n * copyGenerator B n) -
           (1 : CMatrix ι) ⊗ₖ (copyGenerator B n * copyGenerator A n)) := by abel
      _ = _ := by rw [ht]; abel

def genUnit (n : ℕ) (i j : ι) := copyGenerator (Matrix.single i j (1 : ℂ)) n

omit [Fintype ι] in
theorem genUnitStar (n : ℕ) (i j : ι) : (genUnit n i j)ᴴ = genUnit n j i := by
  unfold genUnit
  rw [← genStar]
  simp

theorem genUnitBracket (n : ℕ) (i j k l : ι) :
    genUnit n i j * genUnit n k l - genUnit n k l * genUnit n i j =
      (if j = k then genUnit n i l else 0) - (if l = i then genUnit n k j else 0) := by
  unfold genUnit
  rw [genBracket, genSub]
  by_cases hj : j = k <;> by_cases hl : l = i <;>
    simp [hj,hl,Matrix.single_mul_single_of_ne,genZero]

theorem genUnitPair (n : ℕ) (i j : ι) :
    genUnit n i j * genUnit n j i - genUnit n j i * genUnit n i j =
      genUnit n i i - genUnit n j j := by
  simp only [genUnitBracket, ite_true]

def weight : (n : ℕ) → TensorPower ι n → ι → ℕ
  | 0, _, _ => 0
  | n+1, w, i => (if i = w.1 then 1 else 0) + weight n w.2 i

theorem weightSum : ∀ n (w : TensorPower ι n), ∑ i, weight n w i = n
  | 0, _ => by simp [weight]
  | n+1, w => by simp [weight, Finset.sum_add_distrib, weightSum n, Nat.add_comm]

omit [Fintype ι] in
theorem genDiagonal (i : ι) : ∀ n,
    genUnit n i i = diagonal (fun w : TensorPower ι n => (weight n w i : ℂ))
  | 0 => by ext; simp [genUnit, copyGenerator, weight]
  | n+1 => by
    have ih := genDiagonal i n
    unfold genUnit at *
    change Matrix.single i i (1 : ℂ) ⊗ₖ (1 : CMatrix (TensorPower ι n)) +
      (1 : CMatrix ι) ⊗ₖ copyGenerator (Matrix.single i i (1 : ℂ)) n =
      diagonal (fun w : ι × TensorPower ι n => (((if i = w.1 then 1 else 0 : ℕ) + weight n w.2 i : ℕ) : ℂ))
    rw [ih]
    ext x y
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    by_cases h : a = b <;> by_cases g : x = y <;> by_cases p : i = a <;>
      simp [kroneckerMap_apply, single_apply, h, g, p]

variable {d n : ℕ}

abbrev Word (d n : ℕ) := TensorPower (Fin d) n

def WeightVector (lam : Fin d → ℕ) (x : Word d n → ℂ) : Prop :=
  ∀ i, genUnit n i i *ᵥ x = (lam i : ℂ) • x

def Highest (lam : Fin d → ℕ) (x : Word d n → ℂ) : Prop :=
  WeightVector lam x ∧ ∀ i j : Fin d, i < j → genUnit n i j *ᵥ x = 0

theorem weightSupport {lam : Fin d → ℕ} {x : Word d n → ℂ} :
    WeightVector lam x ↔ ∀ w, x w ≠ 0 → weight n w = lam := by
  constructor
  · intro h w hw
    funext i
    have he := congrFun (h i) w
    rw [genDiagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at he
    exact_mod_cast mul_right_cancel₀ hw he
  · intro h i
    funext w
    rw [genDiagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hz : x w = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [h w hz]

theorem highestSize {lam : Fin d → ℕ} {x : Word d n → ℂ} (hx : x ≠ 0)
    (hh : Highest lam x) : ∑ i, lam i = n := by
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hx
  rw [← weightSupport.mp hh.1 w hw]
  exact weightSum n w

theorem highestLoweringNorm {lam : Fin d → ℕ} {x : Word d n → ℂ} (hh : Highest lam x)
    {i j : Fin d} (hij : i < j) :
    star (genUnit n j i *ᵥ x) ⬝ᵥ (genUnit n j i *ᵥ x) =
      ((lam i : ℂ) - (lam j : ℂ)) * (star x ⬝ᵥ x) := by
  have he := congrArg (fun M : CMatrix (Word d n) => M *ᵥ x) (genUnitPair n i j)
  rw [sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hh.2 i j hij,
    mulVec_zero, sub_zero, hh.1, hh.1] at he
  rw [star_mulVec, genUnitStar, ← dotProduct_mulVec, he, ← sub_smul, dotProduct_smul, smul_eq_mul]

open scoped ComplexOrder in
theorem highestAntitone {lam : Fin d → ℕ} {x : Word d n → ℂ} (hx : x ≠ 0)
    (hh : Highest lam x) : Antitone lam := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hpos : 0 < (star x ⬝ᵥ x).re := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hx)).1
  have hnn := dotProduct_star_self_nonneg (genUnit n j i *ᵥ x)
  rw [highestLoweringNorm hh hlt] at hnn
  have he := (Complex.nonneg_iff.mp hnn).1
  simp only [Complex.mul_re, Complex.sub_re, Complex.natCast_re, Complex.sub_im,
    Complex.natCast_im, sub_self, zero_mul, sub_zero] at he
  exact_mod_cast sub_nonneg.mp (nonneg_of_mul_nonneg_left he hpos)

def GenInvariant (L : Submodule ℂ (Word d n → ℂ)) : Prop :=
  ∀ i j : Fin d, ∀ x ∈ L, genUnit n i j *ᵥ x ∈ L

theorem filterWeights {L : Submodule ℂ (Word d n → ℂ)} (hi : GenInvariant L)
    {x : Word d n → ℂ} (hx : x ∈ L) {w : Word d n} (hw : x w ≠ 0) (s : Finset (Word d n)) :
    ∃ y ∈ L, y w ≠ 0 ∧ ∀ a ∈ s, y a ≠ 0 → weight n a = weight n w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,hw,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨y,hy,hyw,hyf⟩ := ih
    by_cases he : weight n a = weight n w
    · refine ⟨y,hy,hyw,?_⟩
      intro b hb hn
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact he
      · exact hyf b hbs hn
    obtain ⟨i,hne⟩ := Function.ne_iff.mp he
    let z := genUnit n i i *ᵥ y - (weight n a i : ℂ) • y
    have hz (b : Word d n) : z b = ((weight n b i : ℂ) - weight n a i) * y b := by
      unfold z
      rw [Pi.sub_apply, genDiagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, sub_mul]
    refine ⟨z,L.sub_mem (hi i i y hy) (L.smul_mem _ hy),?_,?_⟩
    · rw [hz]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne.symm)) hyw
    intro b hb hn
    rw [hz] at hn
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · simp at hn
    · exact hyf b hbs (right_ne_zero_of_mul hn)

theorem extractWeight {L : Submodule ℂ (Word d n → ℂ)} (hi : GenInvariant L)
    {x : Word d n → ℂ} (hx : x ∈ L) {w : Word d n} (hw : x w ≠ 0) :
    ∃ y ∈ L, y w ≠ 0 ∧ WeightVector (weight n w) y := by
  obtain ⟨y,hy,hn,hf⟩ := filterWeights hi hx hw Finset.univ
  exact ⟨y,hy,hn,weightSupport.mpr (fun a => hf a (Finset.mem_univ _))⟩

theorem shiftedCoordinate {lam : Fin d → ℕ} {x : Word d n → ℂ} (hw : WeightVector lam x)
    (i j : Fin d) {w : Word d n} (hn : (genUnit n i j *ᵥ x) w ≠ 0) (k : Fin d) :
    weight n w k + (if k = j then 1 else 0) = lam k + (if k = i then 1 else 0) := by
  let y := genUnit n i j *ᵥ x
  have he : genUnit n k k * genUnit n i j - genUnit n i j * genUnit n k k =
      (if k = i then genUnit n i j else 0) - (if k = j then genUnit n i j else 0) := by
    rw [genUnitBracket]
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [eq_comm]
  have ha := sub_eq_sub_iff_add_eq_add.mp he
  have hb := congrArg (fun M : CMatrix (Word d n) => (M *ᵥ x) w) ha
  simp only [add_mulVec, ← mulVec_mulVec, Pi.add_apply, hw k, mulVec_smul, Pi.smul_apply,
    smul_eq_mul] at hb
  rw [genDiagonal k, mulVec_diagonal] at hb
  have ht : ((weight n w k : ℂ) + (if k = j then 1 else 0)) * y w =
      ((lam k : ℂ) + (if k = i then 1 else 0)) * y w := by
    have hIf (p : Prop) [Decidable p] :
        ((if p then genUnit n i j else 0) *ᵥ x) w = (if p then 1 else 0 : ℂ) * y w := by
      split <;> simp [y]
    simpa only [y, hIf, add_mul, add_comm] using hb
  have ht' := mul_right_cancel₀ hn ht
  exact_mod_cast ht'

def weightCost (lam : Fin d → ℕ) : ℕ := ∑ i, i.val * lam i

theorem shiftedCost {lam : Fin d → ℕ} {x : Word d n → ℂ} (hw : WeightVector lam x)
    (i j : Fin d) {w : Word d n} (hn : (genUnit n i j *ᵥ x) w ≠ 0) :
    weightCost (weight n w) + j.val = weightCost lam + i.val := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ =>
    congrArg (fun c => k.val * c) (shiftedCoordinate hw i j hn k))
  simpa [Nat.mul_add, Finset.sum_add_distrib, weightCost] using he

theorem highestExists {L : Submodule ℂ (Word d n → ℂ)} (hi : GenInvariant L)
    (hn : L ≠ ⊥) : ∃ lam : Fin d → ℕ, ∃ x ∈ L, x ≠ 0 ∧ Highest lam x := by
  classical
  let s := Finset.univ.filter (fun w : Word d n => ∃ x ∈ L, x w ≠ 0)
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hv0
  have hs : s.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,hb⟩⟩
  obtain ⟨w,hws,hmin⟩ := Finset.exists_min_image s (fun a => weightCost (weight n a)) hs
  obtain ⟨x,hx,hw⟩ := (Finset.mem_filter.mp hws).2
  obtain ⟨y,hy,hyw,hyf⟩ := extractWeight hi hx hw
  refine ⟨weight n w,y,hy,fun hz => hyw (congrFun hz w),hyf,?_⟩
  intro i j hij
  by_contra hz
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hz
  have hle := hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hi i j _ hy,ha⟩)
  have hcost := shiftedCost hyf i j (w := a) ha
  change weightCost (weight n w) ≤ weightCost (weight n a) at hle
  omega

end
end TrimmedKeyl487
