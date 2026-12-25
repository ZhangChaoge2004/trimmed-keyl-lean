import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

open MeasureTheory TopologicalSpace Set Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section

variable {A G H : Type} [MeasurableSpace A] [MetricSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty G]
  [TopologicalSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  {φ : G → H} {B : A → H}

def liftNear (φ : G → H) (B : A → H) (n : ℕ) (x : A) (u : G) :=
  ∃ y, φ y = B x ∧ dist y u ≤ (1/2 : ℝ)^n

omit [MeasurableSpace G] [BorelSpace G] [Nonempty G] in
theorem liftNearEvent (hc : Continuous φ) (hb : Measurable B) (n : ℕ) (u : G) :
    MeasurableSet {x | liftNear φ B n x u} := by
  have he : {x | liftNear φ B n x u} =
      B ⁻¹' (φ '' Metric.closedBall u ((1/2 : ℝ)^n)) := by
    ext x
    simp only [liftNear,mem_ofPred_eq,mem_preimage,mem_image,Metric.mem_closedBall,and_comm]
  rw [he]
  exact hb ((isCompact_closedBall _ _).image hc).isClosed.measurableSet

omit [BorelSpace G] in
theorem liftSelect {D : A → G → Prop} (hc : Continuous φ) (hb : Measurable B)
    (n : ℕ) (hd : ∀ u, MeasurableSet {x | D x u})
    (hex : ∀ x, ∃ i, liftNear φ B n x (denseSeq G i) ∧ D x (denseSeq G i)) :
    ∃ v : A → G, Measurable v ∧ ∀ x, liftNear φ B n x (v x) ∧ D x (v x) := by
  classical
  refine ⟨fun x => denseSeq G (Nat.find (hex x)),?_,fun x => Nat.find_spec (hex x)⟩
  exact (measurable_of_countable (denseSeq G)).comp
    (measurable_find hex fun i => (liftNearEvent hc hb _ _).inter (hd _))

def liftStage (φ : G → H) (B : A → H) (n : ℕ) :=
  {v : A → G // Measurable v ∧ ∀ x, liftNear φ B n x (v x)}

omit [BorelSpace G] in
theorem liftStart (hc : Continuous φ) (hb : Measurable B) (h : ∀ x, ∃ y, φ y = B x) :
    Nonempty (liftStage φ B 0) := by
  have hp (x : A) : ∃ i, liftNear φ B 0 x (denseSeq G i) ∧ True := by
    obtain ⟨y,hy⟩ := h x
    obtain ⟨i,hi⟩ := (denseRange_denseSeq G).exists_dist_lt y
      (show 0 < (1/2 : ℝ)^0 by norm_num)
    exact ⟨i,⟨y,hy,hi.le⟩,trivial⟩
  obtain ⟨v,hv,hp'⟩ := liftSelect (D := fun _ _ => True) hc hb 0 (by simp) hp
  exact ⟨⟨v,hv,fun x => (hp' x).1⟩⟩

theorem liftAdvance (hc : Continuous φ) (hb : Measurable B) (n : ℕ)
    (v : liftStage φ B n) :
    ∃ w : liftStage φ B (n+1), ∀ x, dist (v.val x) (w.val x) ≤ 2*(1/2 : ℝ)^n := by
  let D (x : A) (u : G) := dist (v.val x) u ≤ 2*(1/2 : ℝ)^n
  have hd (u : G) : MeasurableSet {x | D x u} :=
    measurableSet_le (v.property.1.dist measurable_const) measurable_const
  have he (x : A) : ∃ i, liftNear φ B (n+1) x (denseSeq G i) ∧ D x (denseSeq G i) := by
    obtain ⟨y,hy,hdist⟩ := v.property.2 x
    obtain ⟨i,hi⟩ := (denseRange_denseSeq G).exists_dist_lt y
      (show 0 < (1/2 : ℝ)^(n+1) by positivity)
    refine ⟨i,⟨y,hy,hi.le⟩,?_⟩
    unfold D
    refine (dist_triangle _ y _).trans ?_
    rw [dist_comm (v.val x) y]
    rw [pow_succ] at hi
    linarith [dist_nonneg (x := y) (y := v.val x)]
  obtain ⟨w,hw,hp⟩ := liftSelect hc hb (n+1) hd he
  exact ⟨⟨w,hw,fun x => (hp x).1⟩,fun x => (hp x).2⟩

theorem measurableCompactLift (hc : Continuous φ) (hb : Measurable B) (h : ∀ x, ∃ y, φ y = B x) :
    ∃ v : A → G, Measurable v ∧ ∀ x, φ (v x) = B x := by
  let start := Classical.choice (liftStart hc hb h)
  let w : ∀ n, liftStage φ B n :=
    Nat.rec start (fun n v => (liftAdvance hc hb n v).choose)
  let u (n : ℕ) := (w n).val
  have hd (x : A) (n : ℕ) : dist (u n x) (u (n+1) x) ≤ 2*(1/2 : ℝ)^n :=
    (liftAdvance hc hb n (w n)).choose_spec x
  let v (x : A) := limUnder atTop (fun n => u n x)
  have hv (x : A) : Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
    (cauchySeq_of_le_geometric (1/2) 2 (by norm_num) (hd x)).tendsto_limUnder
  refine ⟨v,measurable_of_tendsto_metrizable (fun n => (w n).property.1)
    (tendsto_pi_nhds.mpr hv),?_⟩
  intro x
  have ha (n : ℕ) : ∃ y, φ y = B x ∧ dist y (u n x) ≤ (1/2 : ℝ)^n := (w n).property.2 x
  choose y hy hdist using ha
  have ht : Tendsto y atTop (𝓝 (v x)) := by
    apply (hv x).congr_dist
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).le.trans (hdist n))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp ht)
    (show Tendsto (φ ∘ y) atTop (𝓝 (B x)) by simpa only [Function.comp_def,hy] using
      (tendsto_const_nhds (f := atTop) (x := B x)))

end
end TrimmedKeyl487
