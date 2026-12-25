import Papers.TrimmedKeyl487.BinaryTrial

open QIT MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

/- 保留旧证书中 GaussianTest 的字段与顺序，以下由实际测量和判决逐项给出。 -/
structure GaussianTest (Z : Type*) [MeasurableSpace Z] (M n f R : ℕ) (ε δ : ℝ) where
  law : Measure Z
  prob : IsProbabilityMeasure law
  ent : Z → ℝ
  logSecond : Z → ℝ
  p : ℝ
  q : ℝ
  divergence : ℝ
  planted : 1/128 ≤ p
  p_le_one : p ≤ 1
  null_pos : 0 < q
  null_small : q ≤ δ/(32768*M)
  processing : binaryKL p q ≤ divergence
  chain : divergence ≤ ∫ z, ent z ∂law
  ent_int : Integrable ent law
  second_int : Integrable logSecond law
  ou : ∀ᵐ z ∂law, ent z ≤ (256*ε)^2*logSecond z
  schur : (∫ z, logSecond z ∂law) ≤ 2/(f:ℝ)*((n:ℝ)*R+(n:ℝ)*((n:ℝ)-1)/R)

variable {f n r a : ℕ} [NeZero a] [NeZero f] [NeZero (2*f)]
    {Y : Type} [MeasurableSpace Y] {ε δ : ℝ}

theorem witnessedTest (M : GeneralPOVM Y (Word (2*f) n)) (hr : 0 < r) (hk : 2*r ≤ f)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (K : Kernel (Record (2*f) n Y × (Fin a → CMatrix (Fin (2*f)))) (Fin a → ℝ))
    [IsMarkovKernel K]
    (hp : 1/128 ≤ (plantedLaw (Fin a) M (show f < 2*f by omega) r (256*ε) ⊗ₘ
      Kernel.prodMkLeft (Fin a) K).real (pickEvent ε _ (Fin a)))
    (hq : (independentLaw (Fin a) M r ⊗ₘ
      Kernel.prodMkLeft (Fin a) K).real (pickEvent ε _ (Fin a)) ≤ δ/(32768*a)) :
    let t : f < 2*f := by omega
    let P := plantedLaw (Fin a) M t r (256*ε)
    let Q := independentLaw (Fin a) M r
    ∃ T : GaussianTest (Record (2*f) n Y) a n f r ε δ,
      T.law = recordPrior M r ∧ T.ent = ouRecordEntropy M t r (256*ε) ∧
      T.logSecond = logSecond M t.le r ∧
      T.p = (P ⊗ₘ Kernel.prodMkLeft (Fin a) K).real (pickEvent ε _ (Fin a)) ∧
      T.q = (Q ⊗ₘ Kernel.prodMkLeft (Fin a) K).real (pickEvent ε _ (Fin a)) ∧
      T.divergence = (klDiv P Q).toReal := by
  have t : f < 2*f := by omega
  have k : r ≤ f := by omega
  obtain ⟨ha,hb,_⟩ := plantedScale he hs
  have h1 : 256*ε ≤ 1 := hb.trans (by norm_num)
  obtain ⟨hQ,hP⟩ := queryLawsProb (Fin a) M t hr k ha.le h1
  have hKL := (plantedKLBudget (Fin a) M hr hk he hs).1
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL.le
  have hq1 := hq.trans_lt ((nullRateBounds (NeZero.one_le (n := a)) hd hu).2.1.trans
    (by norm_num : (1:ℝ)/128 < 1))
  obtain ⟨hq0,hbin⟩ := binaryOfFiniteTrial _ _ (Kernel.prodMkLeft (Fin a) K)
    (pickEventMeas ε _ (Fin a)) hfin ((by norm_num : (0:ℝ) < 1/128).trans_le hp) hq1
  have hc := congrArg ENNReal.toReal hKL
  rw [ENNReal.toReal_ofReal (integral_nonneg (ouRecordNonneg M t k ha.le h1))] at hc
  obtain ⟨hsec,hbud⟩ := posteriorBudgetAux M t.le hr hk
  exact ⟨⟨_,marginalProbability M t.le k hr,_,_,_,_,_,hp,measureReal_le_one,hq0,hq,
    hbin,hc.le,(ouBudgetAux M t hr hk ha.le h1).1,hsec,
    ae_of_all _ (ouRecordUpper M t k ha.le h1),hbud⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end TrimmedKeyl487
