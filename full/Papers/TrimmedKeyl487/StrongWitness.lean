import Papers.TrimmedKeyl487.StrongInformation
import Papers.TrimmedKeyl487.ProtocolWitness

open QIT MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
attribute [local instance 2000] Matrix.instMeasurableSpace

theorem jointUpperWitness {d a : ℕ} [NeZero d] {F ε δ : ℝ} (r : ℕ)
    (ha : 1 ≤ a) (hf : 0 ≤ F) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) (hl : δ < 1) :
    ∃ (n : ℕ) (D : Kernel (Outcome d n × (Fin a → CMatrix (Fin d))) (Fin a → ℝ)),
      1 ≤ n ∧ IsMarkovKernel D ∧
      ∀ A, validList F A → listAccuracy (trimmedPOVM d n) r ε δ A (D.sectL A) := by
  obtain ⟨n,hn,hb,_⟩ := upperProtocolWitness (d:=d) r ha hf he hu hd hl
  let D := Kernel.deterministic _ (listJointMeasurable (d:=d) (n:=n) a)
  refine ⟨n,D,hn,by unfold D; infer_instance,?_⟩
  intro A hA
  have hs : D.sectL A =
      Kernel.deterministic (recordEstimates (n:=n) A) (recordEstimatesMeas A) := by
    ext z S _
    rfl
  rw [hs]
  intro ρ hp ht hr
  rw [Measure.deterministic_comp_eq_map (recordEstimatesMeas A),
    map_measureReal_apply (recordEstimatesMeas A) (closeEstimatesMeas _ _),
    sameTarget hp hn A hA,sameRecordLaw]
  exact (protocolAccuracy hp hn ha ht hr A (fun i => (hA i).1) (fun i => (hA i).2.1)
    (fun i => (hA i).2.2) he hu hd hl hf hb).2.1

set_option maxHeartbeats 600000 in
theorem strongWitness :
    ∃ f n : ℕ, ∃ _dim : NeZero (2*f), 2 ≤ f ∧ 1 ≤ n ∧ Real.log (2 * (1:ℝ) / (1/3)) / (1/1024)^2 ≤ (f:ℝ)*1 ∧
      ∃ D : Kernel (Outcome (2*f) n × (Fin 1 → CMatrix (Fin (2*f)))) (Fin 1 → ℝ),
        IsMarkovKernel D ∧ ∀ A, validList (↑(2*f):ℝ) A →
          listAccuracy (trimmedPOVM (2*f) n) 1 (1/1024) ((1/65536)*(1/3)) A (D.sectL A) := by
  let x : ℝ := Real.log (2 * (1:ℝ) / (1/3)) / (1/1024)^2
  let f := max 2 ⌈x⌉₊
  have hf : 2 ≤ f := le_max_left _ _
  have ht : x ≤ (f:ℝ) := (Nat.le_ceil x).trans (Nat.cast_le.mpr (le_max_right _ _))
  let hdim : NeZero (2*f) := ⟨by omega⟩
  obtain ⟨n,D,hn,hD,hp⟩ := jointUpperWitness (d:=2*f) (a:=1) (F:=(↑(2*f):ℝ))
    (ε:=1/1024) (δ:=(1/65536)*(1/3)) 1 le_rfl (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨f,n,hdim,hf,hn,ht.trans_eq (mul_one _).symm,D,hD,hp⟩

end
end TrimmedKeyl487
