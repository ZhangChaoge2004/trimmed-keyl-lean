import Papers.TrimmedKeyl487.FlowIdentity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Fintype.Perm

section
open MeasureTheory
open scoped Matrix.Norms.L2Operator BigOperators
namespace TKBounds

noncomputable local instance rawMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance rawBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance rawCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance rawProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

noncomputable def flagJordanEntry {d n : ℕ} (height : Fin n → Fin (d+1))
    (B U : Mat d) (I J : FlagIndices height) : ℂ :=
  let v := flagAmplitude height U
  tensorGenerator height B v I * star (v J) + v I * star (tensorGenerator height B v J)

noncomputable def rawFlagRead {d n : ℕ} (height : Fin n → Fin (d+1)) (B U : Mat d) : ℂ :=
  ∑ i, ((rowsOfColumns height i:ℂ) + d - 1 - 2*i.val)*((flagConjugate B U i i).re : ℂ)

private theorem mulRightDerivative {d : ℕ} {f g : Mat d → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (Y X : Mat d) :
    rightFlagDerivative (fun z => f z*g z) Y X =
      rightFlagDerivative f Y X * g X + f X * rightFlagDerivative g Y X := by
  unfold rightFlagDerivative
  rw [fderiv_fun_mul ((hf.differentiable (by norm_num)).differentiableAt)
    ((hg.differentiable (by norm_num)).differentiableAt)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- 真正从最高权张量与归一化 U(d) Haar 测度导出流等式。系数尚未在等行块上平均。 -/
theorem rawHighestWeightFlow {d n : ℕ} [NeZero d] (height : Fin n → Fin (d+1))
    (B : Mat d) (hB : star B = B) (I J : FlagIndices height) (g : Mat d → ℂ)
    (hg : ContDiff ℝ 1 g) :
    (∫ z : FlagUnitary d, g z * flagJordanEntry height B z I J ∂flagHaar d) =
      ∫ z : FlagUnitary d, (2*rawFlagRead height B z*g z -
        rightFlagDerivative g (qrTangent (flagConjugate B z)) z) *
          flagOuterEntry height z I J ∂flagHaar d := by
  classical
  let P := fun W : Mat d => flagOuterEntry height W I J
  let H := fun z : FlagUnitary d => flagConjugate B z
  let X := fun z : FlagUnitary d => qrTangent (H z)
  let w := fun (z : FlagUnitary d) (i : Fin d) => ((H z i i).re : ℂ)
  have hp : ContDiff ℝ 1 P := flagOuterSmooth height I J
  have hq := unitaryQRIntegration B hB (fun W => g W*P W) (hg.mul hp)
  have hH : Continuous H := ((((starL' ℝ : Mat d ≃L[ℝ] Mat d).continuous).mul
    continuous_const).mul continuous_id).comp continuous_subtype_val
  have hcH (i j : Fin d) : Continuous (fun z : FlagUnitary d => H z i j) :=
    (flagEntryCLM i j).continuous.comp hH
  have hX : Continuous X := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hji : j < i
    · simpa [X,qrTangent,hji] using hcH i j
    · by_cases hij : i < j
      · simp only [X,qrTangent,hji,hij,↓reduceIte]
        exact continuous_neg.comp (hcH i j)
      · simp [X,qrTangent,hji,hij,continuous_const]
  have hg' : Continuous (fun z : FlagUnitary d => g z) := hg.continuous.comp continuous_subtype_val
  have hcP : Continuous (fun z : FlagUnitary d => P z) := hp.continuous.comp continuous_subtype_val
  have hDir (f : Mat d → ℂ) (hf : ContDiff ℝ 1 f) :
      Continuous (fun z : FlagUnitary d => rightFlagDerivative f (X z) z) :=
    ((hf.continuous_fderiv (by norm_num)).comp continuous_subtype_val).clm_apply
      (continuous_subtype_val.mul hX)
  have hw (i : Fin d) : Continuous (fun z => w z i) :=
    Complex.ofRealCLM.continuous.comp (Complex.reCLM.continuous.comp (hcH i i))
  have hraw : Continuous (fun z : FlagUnitary d => rawFlagRead height B z) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (hw i))
  let V := fun z : FlagUnitary d => flagJordanEntry height B z I J
  have hj (z : FlagUnitary d) : V z = rightFlagDerivative P (X z) z +
      2*(∑ i, (rowsOfColumns height i : ℂ)*w z i)*P z :=
    physicalFlagProjectorQR height z B hB I J
  have hcV : Continuous V := by
    rw [show V = _ from funext hj]
    exact (hDir P hp).add ((continuous_const.mul
      (continuous_finsetSum _ (fun i _ => continuous_const.mul (hw i)))).mul hcP)
  let rhs := fun z : FlagUnitary d => (2*rawFlagRead height B z*g z - rightFlagDerivative g (X z) z)*P z
  have hcR : Continuous rhs := (((continuous_const.mul hraw).mul hg').sub (hDir g hg)).mul hcP
  have hInt {f : FlagUnitary d → ℂ} (hf : Continuous f) : Integrable f (flagHaar d) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z, g z*V z ∂flagHaar d) = ∫ z, rhs z ∂flagHaar d
  have hi : Integrable (fun z : FlagUnitary d => g z*V z) (flagHaar d) := hInt (hg'.mul hcV)
  rw [← sub_eq_zero, ← integral_sub hi (hInt hcR)]
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans hq
  change g z*V z-rhs z =
    rightFlagDerivative (fun W => g W*P W) (X z) z + (2*∑ i,(2*(i.val:ℂ)+1-d)*w z i)*(g z*P z)
  have hwgt : rawFlagRead height B z = (∑ i, (rowsOfColumns height i : ℂ)*w z i) -
      ∑ i, (2*(i.val:ℂ)+1-d)*w z i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change ((_ : ℂ)+d-1-2*i.val)*w z i = _
    ring
  dsimp only [rhs]
  rw [hj,hwgt,mulRightDerivative hg hp]
  ring

end TKBounds
end

section
open MeasureTheory
open scoped Matrix.Norms.L2Operator BigOperators
namespace TKBounds

noncomputable local instance donationMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance donationBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance donationCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance donationProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d
local instance donationRight {d : ℕ} [NeZero d] : (flagHaar d).IsMulRightInvariant := flagHaarRight d

def flagRowClass {d : ℕ} (τ : Fin d → ℕ) (i : Fin d) : Finset (Fin d) :=
  Finset.univ.filter (fun j => τ j = τ i)

noncomputable def classAverage {d : ℕ} (τ : Fin d → ℕ) (a : Fin d → ℂ) (i : Fin d) : ℂ :=
  (∑ j ∈ flagRowClass τ i, a j) / (flagRowClass τ i).card

/-- 如果每个等行块中的积分相等，可用算术均值替换该块的阶梯系数。 -/
theorem sumClassAverage {d : ℕ} (τ : Fin d → ℕ) (a v : Fin d → ℂ)
    (hv : ∀ i j, τ i = τ j → v i = v j) :
    (∑ i, classAverage τ a i * v i) = ∑ i, a i * v i := by
  classical
  let S := flagRowClass τ
  have hs {i j} (h : τ i = τ j) : S i = S j := by simp [S,flagRowClass,h]
  let term := fun i j => if τ j = τ i then (a j * v j)/(S j).card else 0
  have hrow (i) : classAverage τ a i * v i = ∑ j, term i j := by
    change (∑ j ∈ S i, a j) / (S i).card * v i = _
    rw [div_mul_eq_mul_div,Finset.sum_mul,Finset.sum_div]
    change _ = ∑ j, if τ j = τ i then (a j*v j)/(S j).card else 0
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : τ j = τ i := (Finset.mem_filter.mp hj).2
    rw [hs hji,hv j i hji]
  have hcol (j) : (∑ i, term i j) = a j*v j := by
    change (∑ i, if τ j = τ i then (a j*v j)/(S j).card else 0) = _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hset : Finset.univ.filter (fun i => τ j = τ i) = S j := by ext; simp [S,flagRowClass,eq_comm]
    have hcard : (S j).card ≠ 0 := Finset.card_ne_zero.mpr ⟨j,by simp [S,flagRowClass]⟩
    rw [hset]
    field_simp [Nat.cast_ne_zero.mpr hcard]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp only [hcol]

noncomputable def unaveragedCoefficient {d : ℕ} (τ : Fin d → ℕ) (i : Fin d) : ℂ :=
  (τ i : ℂ) + d - 1 - 2*i.val

noncomputable def weightedFlagRead {d : ℕ} (a : Fin d → ℂ) (B X : Mat d) : ℂ :=
  ∑ i, a i * ((flagConjugate B X i i).re : ℂ)

def EqualRowInvariant {d n : ℕ} (height : Fin n → Fin (d+1)) (g : Mat d → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)), (∀ i, rowsOfColumns height (σ i) = rowsOfColumns height i) →
    ∀ z : FlagUnitary d, g (z.val * permFlagMat σ) = g z

/-- 对角矩在等行块内可交换。证明使用实际 Haar 的右乘与外幂投影的置换变换律。 -/
theorem equalRowIntegral {d n : ℕ} [NeZero d] (height : Fin n → Fin (d+1))
    (B : Mat d) (I J : FlagIndices height) (g : Mat d → ℂ) (hg : EqualRowInvariant height g)
    (i j : Fin d) (he : rowsOfColumns height i = rowsOfColumns height j) :
    let v := fun k => ∫ z : FlagUnitary d, ((flagConjugate B z k k).re : ℂ)*
      (g z*flagOuterEntry height z I J) ∂flagHaar d
    v i = v j := by
  classical
  let σ := Equiv.swap i j
  have hσ (k) : rowsOfColumns height (σ k) = rowsOfColumns height k := by
    by_cases hi : k=i
    · subst k; simpa [σ] using he.symm
    · by_cases hj : k=j
      · subst k; simpa [σ] using he
      · simp [σ,Equiv.swap_apply_of_ne_of_ne hi hj]
  let f := fun z : FlagUnitary d => ((flagConjugate B z i i).re : ℂ) *
    (g z * flagOuterEntry height z I J)
  have h := integral_mul_right_eq_self (μ:=flagHaar d) f (permFlagUnitary σ)
  refine h.symm.trans (integral_congr_ae (.of_forall fun z => ?_))
  change ((flagConjugate B (z.val*permFlagMat σ) i i).re : ℂ) *
      (g (z.val*permFlagMat σ)*flagOuterEntry height (z.val*permFlagMat σ) I J) = _
  rw [hg σ hσ z,equalRowProjectorInvariant height σ hσ z I J]
  change (((star (z.val*permFlagMat σ)*B*(z.val*permFlagMat σ)) i i).re : ℂ) * _ = _
  rw [permFlagConjugate]
  simp [σ,Matrix.submatrix_apply,flagConjugate]

/-- 对任何在等行置换下不变的 C¹ 权重，把真实原始 Haar 读数换成捐赠系数读数。 -/
theorem averagedFlagReadIntegral {d n : ℕ} [NeZero d] (height : Fin n → Fin (d+1))
    (B : Mat d) (I J : FlagIndices height) (g : Mat d → ℂ)
    (hc : Continuous g) (hg : EqualRowInvariant height g) :
    let τ := rowsOfColumns height
    (∫ z : FlagUnitary d, weightedFlagRead (classAverage τ (unaveragedCoefficient τ)) B z *
        (g z*flagOuterEntry height z I J) ∂flagHaar d) =
      ∫ z : FlagUnitary d, rawFlagRead height B z * (g z*flagOuterEntry height z I J) ∂flagHaar d := by
  classical
  let τ := rowsOfColumns height
  let P := fun z : FlagUnitary d => g z*flagOuterEntry height z I J
  let w := fun (i : Fin d) (z : FlagUnitary d) => ((flagConjugate B z i i).re : ℂ)*P z
  let v := fun i => ∫ z, w i z ∂flagHaar d
  have hH : Continuous (fun z : FlagUnitary d => flagConjugate B z) :=
    ((((starL' ℝ : Mat d ≃L[ℝ] Mat d).continuous).mul continuous_const).mul continuous_id).comp continuous_subtype_val
  have hP : Continuous P := (hc.comp continuous_subtype_val).mul
    ((flagOuterSmooth height I J).continuous.comp continuous_subtype_val)
  have hw (i : Fin d) : Continuous (w i) := (Complex.ofRealCLM.continuous.comp
    (Complex.reCLM.continuous.comp ((flagEntryCLM i i).continuous.comp hH))).mul hP
  have integralSum (a : Fin d → ℂ) :
      (∫ z : FlagUnitary d, weightedFlagRead a B z * P z ∂flagHaar d) = ∑ i, a i*v i := by
    calc
      _ = ∫ z, ∑ i, a i*w i z ∂flagHaar d := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [weightedFlagRead,Finset.sum_mul,w,mul_assoc]
      _ = ∑ i, ∫ z, a i*w i z ∂flagHaar d := integral_finsetSum _ fun i _ =>
        ((continuous_const.mul (hw i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      _ = _ := by simp only [integral_const_mul,v]
  exact (integralSum _).trans ((sumClassAverage τ _ v
    (fun i j h => equalRowIntegral height B I J g hg i j h)).trans (integralSum _).symm)

end TKBounds
end

section
open MeasureTheory
open scoped Matrix.Norms.L2Operator BigOperators
namespace TKBounds

noncomputable local instance flowMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance flowBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance flowCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance flowProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

noncomputable def donationCoefficient {d n : ℕ} (height : Fin n → Fin (d+1)) : Fin d → ℂ :=
  classAverage (rowsOfColumns height) (unaveragedCoefficient (rowsOfColumns height))

theorem weightedReadSmooth {d : ℕ} (c : Fin d → ℂ) (B : Mat d) :
    ContDiff ℝ 1 (weightedFlagRead c B) := by
  have h : ContDiff ℝ 1 (flagConjugate B) :=
    (((starL' ℝ : Mat d ≃L[ℝ] Mat d).contDiff).mul contDiff_const).mul contDiff_id
  exact ContDiff.sum fun i _ => contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp ((flagEntryCLM i i).contDiff.comp h)))

theorem donatedReadInvariant {d n : ℕ} (height : Fin n → Fin (d+1)) (A : Mat d) :
    EqualRowInvariant height (weightedFlagRead (donationCoefficient height) A) := by
  intro σ hσ U
  let c := donationCoefficient height
  have hc (i) : c (σ i) = c i := by simp [c,donationCoefficient,classAverage,flagRowClass,hσ i]
  unfold weightedFlagRead flagConjugate
  rw [permFlagConjugate]
  simpa only [Matrix.submatrix_apply,hc] using
    Equiv.sum_comp σ (fun i => c i * (((star (U:Mat d)*A*(U:Mat d)) i i).re : ℂ))

noncomputable def keylExponentialWeight {d n : ℕ} (height : Fin n → Fin (d+1)) (A : Mat d)
    (t : ℝ) (U : Mat d) : ℂ := (Real.exp (t*(weightedFlagRead (donationCoefficient height) A U).re) : ℂ)

theorem keylWeightRegular {d n : ℕ} (height : Fin n → Fin (d+1)) (A : Mat d) (t : ℝ) :
    ContDiff ℝ 1 (keylExponentialWeight height A t) ∧
    EqualRowInvariant height (keylExponentialWeight height A t) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
    (contDiff_const.mul (Complex.reCLM.contDiff.comp (weightedReadSmooth _ A)))), ?_⟩
  intro σ hσ U
  unfold keylExponentialWeight
  rw [donatedReadInvariant height A σ hσ U]

private theorem flagQRCoeffContinuous {d : ℕ} (B : Mat d) :
    Continuous (fun z : FlagUnitary d => qrTangent (flagConjugate B z)) := by
  have hH : Continuous (fun z : FlagUnitary d => flagConjugate B z) :=
    ((((starL' ℝ : Mat d ≃L[ℝ] Mat d).continuous).mul continuous_const).mul continuous_id).comp continuous_subtype_val
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hij : Continuous (fun z : FlagUnitary d => flagConjugate B z i j) :=
    (flagEntryCLM i j).continuous.comp hH
  by_cases h : j < i
  · simpa only [qrTangent,h,↓reduceIte] using hij
  · by_cases h' : i < j
    · simp only [qrTangent,h,h',↓reduceIte]
      exact continuous_neg.comp hij
    · simp [qrTangent,h,h',continuous_const]

/-- 已平均 Haar 等式。在真实酉群和具体外幂张量上，不把分部积分作为假设。 -/
theorem highestWeightHaarFlow {d n : ℕ} [NeZero d] (height : Fin n → Fin (d+1))
    (B : Mat d) (hB : star B = B) (I J : FlagIndices height) (g : Mat d → ℂ)
    (hc : ContDiff ℝ 1 g) (hg : EqualRowInvariant height g) :
    (∫ z : FlagUnitary d, g z * flagJordanEntry height B z I J ∂flagHaar d) =
      ∫ z : FlagUnitary d, (2*weightedFlagRead (donationCoefficient height) B z*g z -
        rightFlagDerivative g (qrTangent (flagConjugate B z)) z) * flagOuterEntry height z I J ∂flagHaar d := by
  let P := fun z : FlagUnitary d => flagOuterEntry height z I J
  let gP := fun z : FlagUnitary d => g z*P z
  let common := fun z : FlagUnitary d => rightFlagDerivative g (qrTangent (flagConjugate B z)) z * P z
  have hp : Continuous P := (flagOuterSmooth height I J).continuous.comp continuous_subtype_val
  have hgp : Continuous gP := (hc.continuous.comp continuous_subtype_val).mul hp
  have hd : Continuous (fun z : FlagUnitary d => rightFlagDerivative g (qrTangent (flagConjugate B z)) z) :=
    ((hc.continuous_fderiv (by norm_num)).comp continuous_subtype_val).clm_apply
      (continuous_subtype_val.mul (flagQRCoeffContinuous B))
  have hci : Integrable common (flagHaar d) := (hd.mul hp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have reduce (c : Fin d → ℂ) :
      (∫ z : FlagUnitary d, (2*weightedFlagRead c B z*g z -
        rightFlagDerivative g (qrTangent (flagConjugate B z)) z)*P z ∂flagHaar d) =
      2*(∫ z, weightedFlagRead c B z*gP z ∂flagHaar d) - ∫ z, common z ∂flagHaar d := by
    let F := fun z : FlagUnitary d => (2:ℂ)*(weightedFlagRead c B z*gP z)
    have hF : Integrable F (flagHaar d) :=
      (continuous_const.mul (((weightedReadSmooth c B).continuous.comp continuous_subtype_val).mul hgp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ z, F z-common z ∂flagHaar d := by
        apply integral_congr_ae
        filter_upwards with z
        dsimp only [F,common,gP]
        ring
      _ = _ := by rw [integral_sub hF hci]; simp only [F,integral_const_mul]
  have raw := rawHighestWeightFlow height B hB I J g hc
  let c₀ := unaveragedCoefficient (rowsOfColumns height)
  change _ = ∫ z : FlagUnitary d, (2*weightedFlagRead c₀ B z*g z -
    rightFlagDerivative g (qrTangent (flagConjugate B z)) z)*P z ∂flagHaar d at raw
  rw [raw,reduce,reduce]
  rw [show (∫ z : FlagUnitary d, weightedFlagRead (donationCoefficient height) B z*gP z ∂flagHaar d) =
    ∫ z, weightedFlagRead c₀ B z*gP z ∂flagHaar d from
      averagedFlagReadIntegral height B I J g hc.continuous hg]

/-- MGF 用的真实指数权重满足上述完整 Haar 流等式。 -/
theorem exponentialHighestWeightHaarFlow {d n : ℕ} [NeZero d] (height : Fin n → Fin (d+1))
    (A B : Mat d) (hB : star B = B) (t : ℝ) (I J : FlagIndices height) :
    let g := keylExponentialWeight height A t
    (∫ z : FlagUnitary d, g z * flagJordanEntry height B z I J ∂flagHaar d) =
      ∫ z : FlagUnitary d, (2*weightedFlagRead (donationCoefficient height) B z*g z -
        rightFlagDerivative g (qrTangent (flagConjugate B z)) z)*flagOuterEntry height z I J ∂flagHaar d := by
  obtain ⟨hc,hg⟩ := keylWeightRegular height A t
  exact highestWeightHaarFlow height B hB I J _ hc hg

end TKBounds
end

section
open scoped BigOperators
namespace TKBounds

private theorem selfRow {d : ℕ} (τ : Fin d → ℕ) (i : Fin d) : i ∈ flagRowClass τ i := by
  simp [flagRowClass]

noncomputable def firstEqualRow {d : ℕ} (τ : Fin d → ℕ) (i : Fin d) : Fin d :=
  (flagRowClass τ i).min' ⟨i,selfRow τ i⟩
noncomputable def lastEqualRow {d : ℕ} (τ : Fin d → ℕ) (i : Fin d) : Fin d :=
  (flagRowClass τ i).max' ⟨i,selfRow τ i⟩

theorem rowsAntitone {d n : ℕ} (height : Fin n → Fin (d+1)) : Antitone (rowsOfColumns height) := by
  intro i j hij
  apply Finset.card_le_card
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt (show i.val ≤ j.val from hij) (Finset.mem_filter.mp hc).2⟩

theorem rowClassInterval {d : ℕ} (τ : Fin d → ℕ) (hτ : Antitone τ) (i : Fin d) :
    flagRowClass τ i = Finset.Icc (firstEqualRow τ i) (lastEqualRow τ i) := by
  let s := flagRowClass τ i
  have h1 : firstEqualRow τ i ∈ s := s.min'_mem _
  have h2 : lastEqualRow τ i ∈ s := s.max'_mem _
  ext j
  constructor
  · intro hj
    exact Finset.mem_Icc.mpr ⟨s.min'_le _ hj,s.le_max' _ hj⟩
  · intro hj
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hj
    have hmin : τ (firstEqualRow τ i) = τ i := (Finset.mem_filter.mp h1).2
    have hmax : τ (lastEqualRow τ i) = τ i := (Finset.mem_filter.mp h2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_antisymm ((hτ ha).trans_eq hmin) (hmax.symm.trans_le (hτ hb))⟩

/-- 对有限整数区间用镜像配对推导确切的块平均阶梯；这里的行号以零开始。 -/
theorem donationEndpoints {d n : ℕ} (height : Fin n → Fin (d+1)) (i : Fin d) :
    let τ := rowsOfColumns height
    donationCoefficient height i =
      (τ i:ℂ)+d-1-(firstEqualRow τ i).val-(lastEqualRow τ i).val := by
  classical
  let τ := rowsOfColumns height
  let S := flagRowClass τ i
  let a := firstEqualRow τ i
  let b := lastEqualRow τ i
  have hab : S = Finset.Icc a b := rowClassInterval τ (rowsAntitone height) i
  have inside (k : Fin d) : k ∈ S ↔ a ≤ k ∧ k ≤ b := by rw [hab,Finset.mem_Icc]
  let T := {j : Fin d // j ∈ S}
  have hlo (j : T) : a.val ≤ j.val.val := ((inside j.val).mp j.property).1
  have hhi (j : T) : j.val.val ≤ b.val := ((inside j.val).mp j.property).2
  let mirror := fun j : T =>
    (⟨⟨a.val+b.val-j.val.val, by have := hlo j; have := b.isLt; omega⟩,
      by apply (inside _).mpr
         change a.val ≤ a.val+b.val-j.val.val ∧ a.val+b.val-j.val.val ≤ b.val
         have := hlo j; have := hhi j; omega⟩ : T)
  have hv (j : T) : (mirror j).val.val = a.val+b.val-j.val.val := rfl
  have hm (j : T) : mirror (mirror j) = j := by
    apply Subtype.ext
    apply Fin.ext
    rw [hv,hv]
    have := hhi j
    omega
  let perm := Function.Involutive.toPerm mirror hm
  let m := fun j : T => (j.val.val:ℂ)
  have hmirror : (∑ j : T, m (mirror j)) = ∑ j : T, m j := Equiv.sum_comp perm m
  have hadd (j : T) : m j + m (mirror j) = (a.val:ℂ)+b.val := by
    have hj : j.val.val ≤ a.val+b.val := by have := hhi j; omega
    simp only [m,hv,Nat.cast_sub hj,Nat.cast_add]
    ring
  have h2 : 2*(∑ j : T, m j) = (Fintype.card T:ℂ)*(a.val+b.val) := by
    calc
      _ = (∑ j : T, m j) + ∑ j : T, m (mirror j) := by rw [hmirror]; ring
      _ = _ := by rw [← Finset.sum_add_distrib]; simp [hadd,nsmul_eq_mul]; ring
  have hx : ∀ j : T, τ j.val = τ i := fun j => (Finset.mem_filter.mp j.property).2
  have hcard : Fintype.card T = S.card := Fintype.card_coe _
  have hn : (S.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i,selfRow τ i⟩)
  change (∑ j ∈ S, unaveragedCoefficient τ j) / (S.card:ℂ) = (τ i:ℂ)+d-1-a.val-b.val
  apply (div_eq_iff hn).mpr
  rw [← Finset.sum_attach]
  change (∑ j : T, unaveragedCoefficient τ j.val) = _
  have hr (j : T) : unaveragedCoefficient τ j.val = ((τ i:ℂ)+d-1)-2*m j := by
    simp only [unaveragedCoefficient,hx,m]
  simp only [hr,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,h2,hcard]
  ring

noncomputable def positiveRows {d : ℕ} (τ : Fin d → ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j => 0 < τ j

private theorem endpointsContain {d : ℕ} (τ : Fin d → ℕ) (i : Fin d) :
    firstEqualRow τ i ≤ i ∧ i ≤ lastEqualRow τ i :=
  ⟨Finset.min'_le _ _ (selfRow τ i),Finset.le_max' _ _ (selfRow τ i)⟩

private theorem endpointsHaveRow {d : ℕ} (τ : Fin d → ℕ) (i : Fin d) :
    τ (firstEqualRow τ i) = τ i ∧ τ (lastEqualRow τ i) = τ i := by
  have ha : firstEqualRow τ i ∈ flagRowClass τ i := Finset.min'_mem _ _
  have hb : lastEqualRow τ i ∈ flagRowClass τ i := Finset.max'_mem _ _
  exact ⟨(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2⟩

private theorem realDonation {d n : ℕ} (height : Fin n → Fin (d+1)) (i : Fin d) :
    let τ := rowsOfColumns height
    (donationCoefficient height i).re =
      (τ i:ℝ)+d-1-(firstEqualRow τ i).val-(lastEqualRow τ i).val := by
  rw [donationEndpoints]
  simp

/-- 对真正的列形状，捐赠系数递减且至少是非零行数的负值。 -/
theorem donationShapeBounds {d n : ℕ} (height : Fin n → Fin (d+1)) :
    let τ := rowsOfColumns height
    let c := fun i => (donationCoefficient height i).re
    Antitone c ∧ ∀ i, -((positiveRows τ).card:ℝ) ≤ c i := by
  let τ := rowsOfColumns height
  have hτ : Antitone τ := rowsAntitone height
  constructor
  · intro i j hij
    by_cases he : τ i = τ j
    · change (donationCoefficient height j).re ≤ (donationCoefficient height i).re
      change rowsOfColumns height i = rowsOfColumns height j at he
      simp [donationCoefficient,classAverage,flagRowClass,he]
    · have hstrong : τ j < τ i := lt_of_le_of_ne (hτ hij) (Ne.symm he)
      have hsep : lastEqualRow τ i ≤ firstEqualRow τ j := by
        by_contra! hn
        have hr := hτ hn.le
        rw [(endpointsHaveRow τ i).2,(endpointsHaveRow τ j).1] at hr
        exact (not_le_of_gt hstrong) hr
      have hleft := (endpointsContain τ i).1.trans ((endpointsContain τ i).2.trans hsep)
      have hright := hsep.trans ((endpointsContain τ j).1.trans (endpointsContain τ j).2)
      have h1 : ((firstEqualRow τ i).val:ℝ) ≤ (firstEqualRow τ j).val := by exact_mod_cast (show _ ≤ _ from Fin.le_def.mp hleft)
      have h2 : ((lastEqualRow τ i).val:ℝ) ≤ (lastEqualRow τ j).val := by exact_mod_cast (show _ ≤ _ from Fin.le_def.mp hright)
      have h3 : (τ j:ℝ) ≤ τ i := by exact_mod_cast hstrong.le
      change (donationCoefficient height j).re ≤ (donationCoefficient height i).re
      rw [realDonation,realDonation]
      change (τ j:ℝ)+d-1-(firstEqualRow τ j).val-(lastEqualRow τ j).val ≤
        (τ i:ℝ)+d-1-(firstEqualRow τ i).val-(lastEqualRow τ i).val
      linarith
  · intro i
    have hsub : Finset.Iio (firstEqualRow τ i) ⊆ positiveRows τ := by
      intro j hj
      have hlt := Finset.mem_Iio.mp hj
      have hle := hτ hlt.le
      rw [(endpointsHaveRow τ i).1] at hle
      have hne : τ j ≠ τ i := by
        intro he
        have hmem : j ∈ flagRowClass τ i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
        exact (not_le_of_gt hlt) ((flagRowClass τ i).min'_le j hmem)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Nat.zero_le _).trans_lt (lt_of_le_of_ne hle (Ne.symm hne))⟩
    have ha := Finset.card_le_card hsub
    rw [Fin.card_Iio] at ha
    have h1 : ((firstEqualRow τ i).val:ℝ) ≤ (positiveRows τ).card := by exact_mod_cast ha
    have h2 : ((lastEqualRow τ i).val:ℝ)+1 ≤ d := by exact_mod_cast (lastEqualRow τ i).isLt
    have h3 : (0:ℝ) ≤ τ i := by positivity
    change -((positiveRows τ).card:ℝ) ≤ (donationCoefficient height i).re
    rw [realDonation]
    change _ ≤ (τ i:ℝ)+d-1-(firstEqualRow τ i).val-(lastEqualRow τ i).val
    linarith

/-- 行估计已使用实际形状，含空图和补零行。 -/
theorem shapeDirectionalBounds {d n : ℕ} (height : Fin n → Fin (d+1))
    {H : Mat d} (hH : Herm H) (hcontract : RowContraction H) :
    let c := fun i => (donationCoefficient height i).re
    let k : ℝ := (positiveRows (rowsOfColumns height)).card
    let G := ∑ i, (c i+k)*((H*H) i i).re
    0 ≤ qrDirectional c H H ∧ qrDirectional c H H ≤ 2*G ∧
      |qrDirectional c H (H*H)| ≤ 2*G := by
  obtain ⟨hc,hk⟩ := donationShapeBounds height
  exact qrDirectionalBounds _ _ hc hk hH hcontract

end TKBounds
end

section
open scoped BigOperators Matrix.Norms.L2Operator
namespace TKBounds

private theorem tangentSkew {d : ℕ} {H : Mat d} (hH : Herm H) :
    star (qrTangent H) = -qrTangent H := by
  ext i j
  change star (qrTangent H j i) = -qrTangent H i j
  rcases lt_trichotomy i j with h|h|h
  · simpa [qrTangent,h,h.asymm] using (hH j i).symm
  · subst j; simp [qrTangent]
  · simpa [qrTangent,h,h.asymm] using (hH j i).symm

private noncomputable def diagonalReadMap {d : ℕ} (c : Fin d → ℝ) : Mat d →L[ℝ] ℂ :=
  ∑ i, (c i:ℝ) • (Complex.ofRealCLM.comp (Complex.reCLM.comp (flagEntryCLM i i)))

private theorem diagonalReadMap_apply {d : ℕ} (c : Fin d → ℝ) (X : Mat d) :
    diagonalReadMap c X = ((∑ i, c i*(X i i).re : ℝ):ℂ) := by
  simp [diagonalReadMap,Complex.real_smul,flagEntryCLM]
  rfl

private theorem donationReal {d n : ℕ} (height : Fin n → Fin (d+1)) (i : Fin d) :
    ((donationCoefficient height i).re:ℂ) = donationCoefficient height i := by
  rw [donationEndpoints]
  simp

private theorem donatedReadMap {d n : ℕ} (height : Fin n → Fin (d+1)) (B X : Mat d) :
    weightedFlagRead (donationCoefficient height) B X =
      diagonalReadMap (fun i => (donationCoefficient height i).re) (flagConjugate B X) := by
  simp [weightedFlagRead,diagonalReadMap_apply,donationReal]

/-- 真实酉旗标上donation 读数的 Fréchet 方向导数就是 交换子读数。 -/
theorem donatedReadDerivative {d n : ℕ} (height : Fin n → Fin (d+1)) (A D : Mat d)
    (hD : star D = D) (z : FlagUnitary d) :
    rightFlagDerivative (weightedFlagRead (donationCoefficient height) A)
      (qrTangent (flagConjugate D z)) z =
      (qrDirectional (fun i => (donationCoefficient height i).re) (flagConjugate A z)
        (flagConjugate D z):ℂ) := by
  have hH : star (flagConjugate D z) = flagConjugate D z := by simp [flagConjugate,star_mul,hD,mul_assoc]
  have hh : Herm (flagConjugate D z) := fun i j => (congrFun (congrFun hH j) i).symm
  have he := conjugateTestingDerivative A _ (tangentSkew hh) z
    (diagonalReadMap (fun i => (donationCoefficient height i).re))
  have hf : weightedFlagRead (donationCoefficient height) A =
      fun X => diagonalReadMap (fun i => (donationCoefficient height i).re) (flagConjugate A X) :=
    funext (donatedReadMap height A)
  rw [hf,he,diagonalReadMap_apply]
  rfl

/-- 论文的算子范数条件推出 任意行向量能量收缩。 -/
theorem operatorNormRowContraction {d : ℕ} (A : Mat d) (hA : ‖A‖ ≤ 1) :
    RowContraction A := by
  intro x
  let y : EuclideanSpace ℂ (Fin d) := (EuclideanSpace.equiv _ ℂ).symm (fun i => star (x i))
  let z : EuclideanSpace ℂ (Fin d) := (EuclideanSpace.equiv _ ℂ).symm (A.conjTranspose.mulVec y)
  have hle : ‖z‖ ≤ ‖y‖ := calc
    _ ≤ ‖A.conjTranspose‖*‖y‖ := Matrix.l2_opNorm_mulVec _ _
    _ ≤ 1*‖y‖ := mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_conjTranspose A).trans_le hA) (norm_nonneg _)
    _ = _ := one_mul _
  have hs := pow_le_pow_left₀ (norm_nonneg z) hle 2
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hs
  have hz (j : Fin d) : z j = star (∑ l, x l*A l j) := by
    change (∑ l, star (A l j)*star (x l)) = _
    simp [star_sum,star_mul,mul_comm]
  have hy (i : Fin d) : y i = star (x i) := rfl
  simpa only [hz,hy,norm_star,← Complex.normSq_eq_norm_sq] using hs

/-- 在真酉群、论文算子范数和实际 A² 下，同时控制两个实方向导数。 -/
theorem physicalReadBounds {d n : ℕ} [NeZero d] (height : Fin n → Fin (d+1)) (A : Mat d)
    (hA : star A = A) (hbound : ‖A‖ ≤ 1) (U : FlagUnitary d) :
    let c := donationCoefficient height
    let k : ℝ := (positiveRows (rowsOfColumns height)).card
    let H := flagConjugate A U
    let G := ∑ i, ((c i).re+k)*((H*H) i i).re
    let X := fun D => (rightFlagDerivative (weightedFlagRead c A) (qrTangent (flagConjugate D U)) U).re
    0 ≤ X A ∧ X A ≤ 2*G ∧ |X (A*A)| ≤ 2*G := by
  let H := flagConjugate A U
  have hs : star H = H := by simp [H,flagConjugate,star_mul,hA,mul_assoc]
  have hH : Herm H := fun i j => (congrFun (congrFun hs j) i).symm
  have hU : ‖(U:Mat d)‖=1 := CStarRing.norm_of_mem_unitary U.property
  have hn : ‖H‖ ≤ 1 := calc
    _ ≤ (‖star (U:Mat d)‖*‖A‖)*‖(U:Mat d)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 := by simpa [norm_star,hU] using hbound
  have hB : star (A*A)=A*A := by simp [star_mul,hA]
  have hunit := (Unitary.mem_iff.mp U.property).2
  have hsq : flagConjugate (A*A) U = H*H := by
    calc
      _ = star (U:Mat d) * (A * ((U.val * star U.val) * (A*U.val))) := by
        rw [hunit,one_mul]; simp [flagConjugate,mul_assoc]
      _ = _ := by simp only [H,flagConjugate,mul_assoc]
  have hb := shapeDirectionalBounds height hH (operatorNormRowContraction H hn)
  dsimp only
  rw [donatedReadDerivative height A A hA U,donatedReadDerivative height A (A*A) hB U,hsq]
  exact hb

end TKBounds
end

section
open scoped BigOperators
namespace TKBounds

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

noncomputable def normalizedFlagProjector {d n : ℕ} (height : Fin n → Fin (d+1)) (U : FlagUnitary d) :
    Matrix (FlagIndices height) (FlagIndices height) ℂ :=
  fun I J => flagOuterEntry height U I J / (flagNormFactor height:ℂ)

/-- 外幂旗标的具体矩阵确实是自伴幂等的迹一投影。 -/
theorem normalizedFlagProjection {d n : ℕ} (height : Fin n → Fin (d+1)) (U : FlagUnitary d) :
    let P := normalizedFlagProjector height U
    P.conjTranspose = P ∧ P*P=P ∧ P.trace=1 := by
  classical
  let C : ℂ := flagNormFactor height
  let v := flagAmplitude height U
  have hpos : 0 < flagNormFactor height := Finset.prod_pos (fun b _ => Nat.factorial_pos _)
  have hC : C ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hn : (∑ K, star (v K)*v K) = C := highestFlagNorm height U
  have entry (I J) : normalizedFlagProjector height U I J = v I*star (v J)/C := rfl
  refine ⟨?_,?_,?_⟩
  · ext I J
    simp [Matrix.conjTranspose_apply,entry,C,mul_comm]
  · ext I J
    rw [Matrix.mul_apply]
    simp only [entry]
    calc
      _ = ∑ K, (v I*star (v J)/(C*C))*(star (v K)*v K) := by
        apply Finset.sum_congr rfl
        intro K _
        ring
      _ = _ := by rw [← Finset.mul_sum,hn]; field_simp
  · change (∑ I, normalizedFlagProjector height U I I) = 1
    simp only [entry]
    rw [← Finset.sum_div]
    have hh : (∑ i, v i*star (v i)) = C :=
      (Finset.sum_congr rfl (fun i _ => mul_comm (v i) (star (v i)))).trans hn
    rw [hh,div_self hC]

end TKBounds
end

section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace TKBounds

noncomputable local instance normalizedMeas {d : ℕ} : MeasurableSpace (FlagUnitary d) := borel _
local instance normalizedBorel {d : ℕ} : BorelSpace (FlagUnitary d) := ⟨rfl⟩
local instance normalizedCompact {d : ℕ} [NeZero d] : CompactSpace (FlagUnitary d) := flagUnitaryCompact d
local instance normalizedProb {d : ℕ} [NeZero d] : IsProbabilityMeasure (flagHaar d) := flagHaarProbability d

private theorem weightChain {d n : ℕ} (height : Fin n → Fin (d+1)) (A : Mat d) (t : ℝ)
    (Y : Mat d) (z : FlagUnitary d) :
    let f := weightedFlagRead (donationCoefficient height) A
    rightFlagDerivative (keylExponentialWeight height A t) Y z =
      ((t*(rightFlagDerivative f Y z).re:ℝ):ℂ) * keylExponentialWeight height A t z := by
  let f := weightedFlagRead (donationCoefficient height) A
  let w := keylExponentialWeight height A t
  let D := (z:Mat d)*Y
  let p := fun s : ℝ => (z:Mat d) + s • D
  have hp : HasDerivAt p D 0 := by
    change HasDerivAt (fun s : ℝ => z.val+s • D) D 0
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (0:ℝ)).smul_const D
  have h0 : z.val = p 0 := by simp [p]
  have hf : HasDerivAt (fun s => f (p s)) (rightFlagDerivative f Y z) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 (((weightedReadSmooth _ A).differentiable (by norm_num)).differentiableAt.hasFDerivAt) hp h0
  have hw : HasDerivAt (fun s => w (p s)) (rightFlagDerivative w Y z) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 ((((keylWeightRegular height A t).1.differentiable (by norm_num)).differentiableAt).hasFDerivAt) hp h0
  have hr := HasFDerivAt.comp_hasDerivAt 0 Complex.reCLM.hasFDerivAt hf
  have hexp := (hr.const_mul t).exp
  have hcast := HasFDerivAt.comp_hasDerivAt 0 Complex.ofRealCLM.hasFDerivAt hexp
  have he := hw.unique hcast
  simpa [w,keylExponentialWeight,f,Function.comp_def,← h0,mul_comm]
    using he

/-- 把指数权重的真实微分写成论文的交换子读数。 -/
theorem keylWeightDerivative {d n : ℕ} (height : Fin n → Fin (d+1)) (A D : Mat d)
    (hD : star D=D) (t : ℝ) (z : FlagUnitary d) :
    rightFlagDerivative (keylExponentialWeight height A t) (qrTangent (flagConjugate D z)) z =
      ((t*qrDirectional (fun i => (donationCoefficient height i).re) (flagConjugate A z)
        (flagConjugate D z):ℝ):ℂ)*keylExponentialWeight height A t z := by
  simpa only [donatedReadDerivative height A D hD z,Complex.ofReal_re] using
    weightChain height A t (qrTangent (flagConjugate D z)) z

/-- 用迹一旗标投影和实际指数权重，积分恒等式中所有方向均已算出。 -/
theorem normalizedExponentialFlow {d n : ℕ} [NeZero d] (height : Fin n → Fin (d+1))
    (A B : Mat d) (hB : star B=B) (t : ℝ) (I J : FlagIndices height) :
    let c := donationCoefficient height
    let w := keylExponentialWeight height A t
    (∫ z : FlagUnitary d, (w z*flagJordanEntry height B z I J)/(flagNormFactor height:ℂ) ∂flagHaar d) =
      ∫ z : FlagUnitary d, (2*weightedFlagRead c B z -
        ((t*qrDirectional (fun i => (c i).re) (flagConjugate A z) (flagConjugate B z):ℝ):ℂ))*
        w z * normalizedFlagProjector height z I J ∂flagHaar d := by
  dsimp only
  rw [integral_div,exponentialHighestWeightHaarFlow height A B hB t I J,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  rw [keylWeightDerivative height A B hB t z]
  unfold normalizedFlagProjector
  ring

/-- 对所有形状，真实 Haar 平均的迹为一。到整个 Schur 子空间的算子等式还需要最高权线唯一性。 -/
theorem normalizedHaarTrace {d n : ℕ} [NeZero d] (height : Fin n → Fin (d+1)) :
    (∑ I : FlagIndices height, ∫ z : FlagUnitary d, normalizedFlagProjector height z I I ∂flagHaar d) = 1 := by
  have hint (I : FlagIndices height) : Integrable (fun z : FlagUnitary d => normalizedFlagProjector height z I I) (flagHaar d) :=
    (((flagOuterSmooth height I I).continuous.comp continuous_subtype_val).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum Finset.univ (fun i _ => hint i)]
  have hh (z : FlagUnitary d) : (∑ I, normalizedFlagProjector height z I I)=1 := (normalizedFlagProjection height z).2.2
  simp only [hh,integral_const,probReal_univ,one_smul]

end TKBounds
end

section
open scoped BigOperators
namespace TKBounds

private def replaceSlot {d n : ℕ} (height : Fin n → Fin (d+1)) (b : Fin n)
    (j : Fin (height b).val) (I : FlagIndices height) (k : Fin d) : FlagIndices height :=
  Function.update I b (Function.update (I b) j k)

private theorem restoreSlot {d n : ℕ} (height : Fin n → Fin (d+1)) (b : Fin n)
    (j : Fin (height b).val) (I : FlagIndices height) (k : Fin d) :
    replaceSlot height b j (replaceSlot height b j I k) (I b j) = I := by
  funext c l
  by_cases hc : c = b
  · subst c
    by_cases hl : l = j
    · subst l; simp [replaceSlot]
    · simp [replaceSlot]
  · simp [replaceSlot,Function.update_of_ne hc]

private noncomputable def flipSlot {d n : ℕ} (height : Fin n → Fin (d+1)) (b : Fin n)
    (j : Fin (height b).val) : Equiv.Perm (FlagIndices height × Fin d) :=
  Function.Involutive.toPerm (fun p => (replaceSlot height b j p.1 p.2,p.1 b j)) (by
    rintro ⟨I,k⟩
    change (replaceSlot height b j (replaceSlot height b j I k) (I b j),
      replaceSlot height b j I k b j) = (I,k)
    rw [restoreSlot]
    simp [replaceSlot])

private theorem slotHermitianSum {d n : ℕ} (height : Fin n → Fin (d+1)) (B : Mat d)
    (hB : Herm B) (u v : FlagIndices height → ℂ) (b : Fin n) (j : Fin (height b).val) :
    (∑ I, ∑ k, star (u I) * (B (I b j) k * v (replaceSlot height b j I k))) =
    ∑ I, ∑ k, star (B (I b j) k * u (replaceSlot height b j I k)) * v I := by
  classical
  let f := fun p : FlagIndices height × Fin d =>
    star (u p.1) * (B (p.1 b j) p.2 * v (replaceSlot height b j p.1 p.2))
  let σ := flipSlot height b j
  have swap (I : FlagIndices height) (k : Fin d) :
      f (σ (I,k)) = star (B (I b j) k*u (replaceSlot height b j I k))*v I := by
    change star (u (replaceSlot height b j I k))*
      (B (replaceSlot height b j I k b j) (I b j)*
        v (replaceSlot height b j (replaceSlot height b j I k) (I b j))) = _
    rw [restoreSlot,star_mul,← hB (I b j) k]
    simp [replaceSlot,mul_assoc]
  calc
    _ = ∑ p : FlagIndices height × Fin d, f p := (Fintype.sum_prod_type f).symm
    _ = ∑ p : FlagIndices height × Fin d, f (σ p) := (Equiv.sum_comp σ f).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [swap]

/-- 每个张量槽上的 Hermitian B 之和对完整张量坐标的标准内积自伴。 -/
theorem tensorGeneratorHermitian {d n : ℕ} (height : Fin n → Fin (d+1)) (B : Mat d)
    (hB : Herm B) (u v : FlagIndices height → ℂ) :
    (∑ I, star (u I) * tensorGenerator height B v I) =
    ∑ I, star (tensorGenerator height B u I) * v I := by
  classical
  unfold tensorGenerator
  simp only [Finset.mul_sum,star_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun I b => ∑ j : Fin (height b).val, ∑ k, star (u I) *
        (B (I b j) k*v (Function.update I b (Function.update (I b) j k)))),
      Finset.sum_comm (f:=fun I b => ∑ j : Fin (height b).val, ∑ k, star
        (B (I b j) k*u (Function.update I b (Function.update (I b) j k)))*v I)]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm (s:=Finset.univ (α:=FlagIndices height)) (t:=Finset.univ (α:=Fin (height b).val)),
      Finset.sum_comm (s:=Finset.univ (α:=FlagIndices height)) (t:=Finset.univ (α:=Fin (height b).val))]
  exact Finset.sum_congr rfl (fun j _ => slotHermitianSum height B hB u v b j)

end TKBounds
end
