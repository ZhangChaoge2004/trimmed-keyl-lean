import Papers.TrimmedKeyl487.FlowBasis
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Bochner.Set

section
namespace TKBounds

noncomputable def rate (r F L ε : ℝ) : ℝ :=
  L / ε^2 + min (Real.sqrt (r * F * L) / ε) ((F * L / ε^2) ^ (2/3 : ℝ))

private theorem saturationBudget {B N : ℝ} (hB : 0 ≤ B) (hN : 0 ≤ N)
    (h : 256 * B ^ (2/3 : ℝ) ≤ N) : 3072 * B ≤ N * Real.sqrt N := by
  let u := B ^ (1/3 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg hB _
  have h2 : u^2 = B ^ (2/3 : ℝ) := by
    change (B ^ (1/3 : ℝ))^2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
    norm_num
  have h3 : u^3 = B := by
    change (B ^ (1/3 : ℝ))^3 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
    norm_num
  rw [← h2] at h
  have hs : 16*u ≤ Real.sqrt N := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < 16*u + Real.sqrt N by
      linarith [Real.sqrt_nonneg N]), Real.sq_sqrt hN]
  have hp := mul_le_mul h hs (by linarith : 0 ≤ 16*u) hN
  nlinarith only [hp,h3,hB]

theorem copyBudget256 {N r F L ε q : ℝ} (hN : 0 < N) (hr : 0 ≤ r) (hF : 0 ≤ F)
    (hL : 0 ≤ L) (hε : 0 < ε) (hqr : q ≤ r) (hqK : q ≤ 12 * Real.sqrt N)
    (hbudget : 256 * rate r F L ε ≤ N) :
    256 * L ≤ N * ε^2 ∧ 128 * L * (N + q*F) ≤ N^2 * ε^2 := by
  have he2 := sq_pos_of_pos hε
  have hP := div_nonneg hL he2.le
  have hR := div_nonneg (Real.sqrt_nonneg (r*F*L)) hε.le
  have hS := Real.rpow_nonneg (div_nonneg (mul_nonneg hF hL) he2.le) (2/3 : ℝ)
  unfold rate at hbudget
  have hp0 : 256 * (L / ε^2) ≤ N := by linarith [le_min hR hS]
  have hp : 256 * L ≤ N * ε^2 := by
    apply (div_le_iff₀ he2).mp
    linarith only [hp0, (show 256 * (L/ε^2) = 256*L/ε^2 by ring)]
  have hgeo : 256 * L * (q*F) ≤ N^2 * ε^2 := by
    rcases le_total (Real.sqrt (r*F*L)/ε) ((F*L/ε^2)^(2/3:ℝ)) with h | h
    · rw [min_eq_left h] at hbudget
      have hR' : 16 * Real.sqrt (r*F*L) ≤ N * ε := by
        apply (div_le_iff₀ hε).mp
        rw [mul_div_assoc]
        linarith
      have hs := mul_self_le_mul_self (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hR'
      have hf := mul_le_mul_of_nonneg_right hqr (mul_nonneg hF hL)
      nlinarith only [hs, Real.sq_sqrt (mul_nonneg (mul_nonneg hr hF) hL), hf]
    · rw [min_eq_right h] at hbudget
      have hb := saturationBudget (div_nonneg (mul_nonneg hF hL) he2.le) hN.le
        (show 256*(F*L/ε^2)^(2/3:ℝ) ≤ N by linarith)
      rw [← mul_div_assoc] at hb
      have hb' := (div_le_iff₀ he2).mp hb
      have hg := mul_le_mul_of_nonneg_right hqK (mul_nonneg hF hL)
      have hs := mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg N)
      have hn := Real.sq_sqrt hN.le
      calc
        _ ≤ 3072 * (F*L) * Real.sqrt N := by linarith only [hg]
        _ ≤ (N * Real.sqrt N * ε^2) * Real.sqrt N := hs
        _ = N^2 * ε^2 := by linear_combination N * ε^2 * hn
  have hpN := mul_le_mul_of_nonneg_right hp hN.le
  exact ⟨hp, by linarith only [hpN,hgeo]⟩

private theorem logEightLower : (1:ℝ) ≤ Real.log 8 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have he : Real.log (8:ℝ) = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  norm_num at h
  linarith

theorem confidence256 {M : ℕ} {N r F ε δ q : ℝ} (hM : 1 ≤ M) (hN : 0 < N)
    (hr : 0 ≤ r) (hF : 0 ≤ F) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hq : 0 ≤ q) (hqr : q ≤ r) (hqK : q ≤ 12 * Real.sqrt N)
    (hbudget : 256 * rate r F (Real.log (2*M/δ)) ε ≤ N) :
    Real.exp (-(Real.log 8)*N*ε/8) +
      2*M*Real.exp (-(N^2 * ε^2) / (64*(N+q*F))) ≤ δ := by
  let L := Real.log (2*(M:ℝ)/δ)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hratio : (2:ℝ) ≤ 2*(M:ℝ)/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlog : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hratio
  have hden : 0 < N+q*F := add_pos_of_pos_of_nonneg hN (mul_nonneg hq hF)
  obtain ⟨hp,hg⟩ := copyBudget256 hN hr hF hL hε hqr hqK hbudget
  have ha : L ≤ Real.log 8*N*ε/8 := by
    have hsmall := mul_le_mul_of_nonneg_left hε1 (mul_nonneg hN.le hε.le)
    have hh := mul_le_mul_of_nonneg_right logEightLower (mul_nonneg hN.le hε.le)
    nlinarith only [hp,hsmall,hh,hL]
  have hb : 2*L ≤ N^2*ε^2/(64*(N+q*F)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hg]
  have hExp : Real.exp (-L) = δ/(2*M) := by
    dsimp only [L]
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hhalf : Real.exp (-L) ≤ δ/2 := by
    rw [hExp]
    exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
  have hfirst : Real.exp (-(Real.log 8)*N*ε/8) ≤ δ/2 :=
    (Real.exp_le_exp.mpr (by linarith only [ha])).trans hhalf
  have hsecond : 2*(M:ℝ)*Real.exp (-(N^2*ε^2)/(64*(N+q*F))) ≤ δ/2 := by
    calc
      _ ≤ 2*(M:ℝ)*Real.exp (-L-L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        linarith only [hb, (show -(N^2*ε^2)/(64*(N+q*F)) = -(N^2*ε^2/(64*(N+q*F))) by ring)]
      _ = δ * Real.exp (-L) := by
        rw [sub_eq_add_neg, Real.exp_add]
        have hz : 2 * (M:ℝ) * Real.exp (-L) = δ := by rw [hExp]; field_simp
        linarith only [congrArg (fun a : ℝ => a * Real.exp (-L)) hz]
      _ ≤ δ/2 := by
        have hh : Real.exp (-L) ≤ (1:ℝ)/2 := by
          rw [hExp]
          apply (div_le_iff₀ (by positivity)).mpr
          linarith
        linarith only [mul_le_mul_of_nonneg_left hh hδ.le]
  linarith

end TKBounds
end

section
open MeasureTheory Set
open scoped BigOperators

namespace TKBounds

/-- 截断后仍对原概率测度积分。V 是 q 乘以中心化后的平方 Frobenius 预算的上界。 -/
def TruncMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (good : Set Ω)
    (e : Ω → ℝ) (N x V : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
    let Y := good.indicator (fun z => Real.exp (N*t*e z))
    Integrable Y μ ∧ (∫ z, Y z ∂μ) ≤ Real.exp (t*N*x/4 + (3*N/2+V)*t^2)

theorem truncatedChernoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {good : Set Ω} {e : Ω → ℝ} {N x V : ℝ}
    (hN : 0 < N) (hx : 0 < x) (hx1 : x ≤ 1) (hV : 0 ≤ V)
    (hmgf : TruncMoment μ good e N x V) :
    μ.real {z | z ∈ good ∧ x < e z} ≤ Real.exp (-(N^2*x^2)/(16*(N+V))) := by
  classical
  let t := N*x/(4*(N+V))
  have hD : 0 < N+V := by linarith
  have ht : 0 < t := div_pos (mul_pos hN hx) (by positivity)
  have ht1 : t ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0<4*(N+V))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hx1 hN.le]
  obtain ⟨hI,hE⟩ := hmgf t ht.le ht1
  let Y := good.indicator (fun z => Real.exp (N*t*e z))
  have hY : 0 ≤ᵐ[μ] Y := Filter.Eventually.of_forall fun z => by
    by_cases hz : z ∈ good <;> simp [Y,hz, (Real.exp_pos _).le]
  have hmark := mul_meas_ge_le_integral_of_nonneg hY hI (Real.exp (N*t*x))
  have hsub : {z | z ∈ good ∧ x < e z} ⊆ {z | Real.exp (N*t*x) ≤ Y z} := by
    rintro z ⟨hz,he⟩
    change Real.exp (N*t*x) ≤ good.indicator (fun w => Real.exp (N*t*e w)) z
    rw [Set.indicator_of_mem hz]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he.le (mul_pos hN ht).le)
  have hprob : μ.real {z | z ∈ good ∧ x < e z} ≤
      Real.exp (t*N*x/4 + (3*N/2+V)*t^2) / Real.exp (N*t*x) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmark.trans hE)
  rw [← Real.exp_sub] at hprob
  apply hprob.trans (Real.exp_le_exp.mpr ?_)
  dsimp [t]
  field_simp [ne_of_gt hD]
  nlinarith [mul_nonneg (sq_nonneg (N*x)) (show 0 ≤ N+2*V by linarith)]

theorem shapeAtRealCut {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (J : Ω → ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hshape : ∀ v : ℕ, 1 ≤ v → μ.real {z | v ≤ J z} ≤ Real.exp (-Real.log 8 * v)) :
    μ.real {z | a < (J z : ℝ)} ≤ Real.exp (-Real.log 8 * a) := by
  let v := ⌊a⌋₊+1
  have hsub : {z | a < (J z : ℝ)} ⊆ {z | v ≤ J z} := by
    intro z hz
    change a < (J z : ℝ) at hz
    exact Nat.succ_le_of_lt ((Nat.floor_lt ha).mpr hz)
  have hcut : a < (v : ℝ) := by simpa [v] using Nat.lt_floor_add_one a
  apply (measureReal_mono hsub).trans ((hshape v (by dsimp [v]; omega)).trans ?_)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcut.le (by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
    linarith))

/-- upper.tex 130–141，在一个共用的好形状上合并整表的两个尾部。 -/
theorem listTailFromMoments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : ℕ} (J : Ω → ℕ) (err : Fin M → Ω → ℝ)
    {N ε q F : ℝ} (hN : 0 < N) (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 ≤ q) (hF : 0 ≤ F)
    (hshape : ∀ v : ℕ, 1 ≤ v → μ.real {z | v ≤ J z} ≤ Real.exp (-Real.log 8 * v))
    (hmgf : ∀ i (s : Bool), TruncMoment μ {z | (J z : ℝ) ≤ N*ε/8}
      (fun z => if s then err i z / 2 else -(err i z / 2)) N (ε/2) (q*F)) :
    μ.real {z | ∃ i, ε < |err i z|} ≤ Real.exp (-Real.log 8*N*ε/8) +
      2*M*Real.exp (-(N^2*ε^2)/(64*(N+q*F))) := by
  classical
  let good : Set Ω := {z | (J z : ℝ) ≤ N*ε/8}
  let pos (i : Fin M) : Set Ω := {z | z ∈ good ∧ ε/2 < err i z/2}
  let neg (i : Fin M) : Set Ω := {z | z ∈ good ∧ ε/2 < -(err i z/2)}
  let b := Real.exp (-(N^2 * ε^2)/(64*(N+q*F)))
  have half : 0 < ε/2 := by linarith
  have half1 : ε/2 ≤ 1 := by linarith
  have hs (i : Fin M) : μ.real (pos i) ≤ b ∧ μ.real (neg i) ≤ b := by
    have hconst : -(N^2*(ε/2)^2)/(16*(N+q*F)) = -(N^2*ε^2)/(64*(N+q*F)) := by
      field_simp [(show 0 < N+q*F from add_pos_of_pos_of_nonneg hN (mul_nonneg hq hF)).ne']
      ring
    constructor
    · simpa only [Bool.true_eq, ↓reduceIte, hconst, b, pos, good] using
        truncatedChernoff μ hN half half1 (mul_nonneg hq hF) (hmgf i true)
    · simpa only [Bool.false_eq_true, ↓reduceIte, hconst, b, neg, good] using
        truncatedChernoff μ hN half half1 (mul_nonneg hq hF) (hmgf i false)
  have hsub : {z | ∃ i, ε < |err i z|} ⊆ {z | N*ε/8 < (J z : ℝ)} ∪ ⋃ i, (pos i ∪ neg i) := by
    rintro z ⟨i,hi⟩
    by_cases hz : z ∈ good
    · right
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_⟩
      rcases lt_abs.mp hi with he | he
      · exact Or.inl ⟨hz, by linarith⟩
      · exact Or.inr ⟨hz, by linarith⟩
    · left
      change ¬ (J z : ℝ) ≤ N*ε/8 at hz
      exact lt_of_not_ge hz
  have hbad := shapeAtRealCut μ J (by positivity : 0 ≤ N*ε/8) hshape
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-Real.log 8*(N*ε/8)) + ∑ _i : Fin M, (b+b) := by
      apply add_le_add hbad
      apply (measureReal_iUnion_fintype_le _).trans
      exact Finset.sum_le_sum (fun i _ => (measureReal_union_le (pos i) (neg i)).trans
        (add_le_add (hs i).1 (hs i).2))
    _ = _ := by simp [b]; ring_nf

end TKBounds
end

section
open MeasureTheory
namespace TKBounds

noncomputable def queryError {Ω : Type*} {d : ℕ} (report : Ω → Mat d) (ρ A : Mat d) (z : Ω) : ℝ :=
  ((report z * A).trace).re - ((ρ * A).trace).re

/-- 上界的条件终点。law、report、J 均先于待查询列表固定。 -/
theorem upperFromTruncatedMGF {Ω : Type*} [MeasurableSpace Ω] {d N r M : ℕ}
    (law : Mat d → Measure Ω) (report : Ω → Mat d) (J : Ω → ℕ)
    (ρ : Mat d) [IsProbabilityMeasure (law ρ)] (A : Fin M → Mat d)
    {ε δ F q : ℝ} (hN : 0 < N) (hM : 1 ≤ M) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hF : 0 ≤ F)
    (hq : 0 ≤ q) (hqr : q ≤ r) (hqK : q ≤ 12*Real.sqrt N)
    (hshape : ∀ v : ℕ, 1 ≤ v →
      (law ρ).real {z | v ≤ J z} ≤ Real.exp (-Real.log 8*v))
    (hmoment : ∀ i (s : Bool), TruncMoment (law ρ) {z | (J z : ℝ) ≤ N*ε/8}
      (fun z => if s then queryError report ρ (A i) z / 2 else -(queryError report ρ (A i) z / 2))
      N (ε/2) (q*F))
    (hbudget : 256*rate r F (Real.log (2*M/δ)) ε ≤ N) :
    (law ρ).real {z | ∃ i, ε < |queryError report ρ (A i) z|} ≤ δ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  exact (listTailFromMoments (law ρ) J (fun i => queryError report ρ (A i))
    hn hε hε1 hq hF hshape hmoment).trans
    (confidence256 hM hn (Nat.cast_nonneg _) hF hε hε1 hδ hδ1 hq hqr hqK hbudget)


end TKBounds
end
