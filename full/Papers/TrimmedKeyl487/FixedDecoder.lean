import Papers.TrimmedKeyl487.CountableNear
import Papers.TrimmedKeyl487.ReadBound

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {d m n r a : ℕ} {F ε c : ℝ}

theorem countableDecoder {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    (D : ℕ → Kernel Y Z) (hd : ∀ i, IsMarkovKernel (D i))
    {b : X → ℕ} (hb : Measurable b) :
    ∃ K : Kernel (Y × X) Z, IsMarkovKernel K ∧ ∀ x, K.sectL x = D (b x) := by
  have hm : Measurable (fun p : Y × ℕ => D p.2 p.1) :=
    measurable_from_prod_countable_left fun i => (D i).measurable
  let K : Kernel (Y × X) Z :=
    ⟨fun p => D (b p.2) p.1,hm.comp (measurable_fst.prodMk (hb.comp measurable_snd))⟩
  refine ⟨K,⟨fun p => (hd (b p.2)).isProbabilityMeasure p.1⟩,fun x => ?_⟩
  ext y S _
  rfl

theorem fixedDecoder [NeZero d] (M : GeneralPOVM Y (Word d n))
    (h : m ≤ d) (hm : 0 < m) (hf : (m : ℝ) ≤ F) (he : 0 < ε)
    (hs : fixedSuccess M r a F ε c) :
    ∃ K : Kernel (Y × (Fin a → CMatrix (Fin m))) (Fin a → ℝ), IsMarkovKernel K ∧
      ∀ (ρ : CMatrix (Fin d)) (hp : ρ.PosSemidef), ρ.trace = 1 → ρ.rank ≤ r →
        ∀ y : Fin a → CMatrix (Fin m), (∀ i, (y i).IsHermitian) →
          separatesAt ε c (K.sectL y ∘ₘ stateBorn M hp)
            (fun i => (ρ * plantedQuery h (y i)).trace.re) := by
  obtain ⟨u,b,hu,hb,ha⟩ := nearPlanted a h hm hf he
  choose D hD hd using fun i => hs (u i) (hu i)
  obtain ⟨K,hK,hsK⟩ := countableDecoder D hD hb
  refine ⟨K,hK,fun ρ hp ht hr y hy => ?_⟩
  rw [hsK]
  refine separatesApprox he _ (hd (b y) ρ hp ht hr) fun i => ?_
  exact stateReadNear hp ht (hu (b y) i).1 (plantedValid h hm (hy i)).1 (ha y hy i)

end
end TrimmedKeyl487
