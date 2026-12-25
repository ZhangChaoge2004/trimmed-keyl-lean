import Papers.TrimmedKeyl487.NormalFourth

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
namespace TrimmedKeyl487
noncomputable section

variable {A ι J : Type} [MeasurableSpace A] [Fintype ι] [Fintype J]

theorem pairCoordinates (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Y : J → A → ℝ) (hm : ∀ j, Measurable (Y j)) (hl : ∀ j, μ.map (Y j) = ν)
    (hp : μ.map (fun x j => Y j x) = Measure.pi fun _ => ν) (e : ι ⊕ ι → J)
    (he : Function.Injective e) :
    MeasurePreserving (fun x i => (Y (e (.inl i)) x,Y (e (.inr i)) x)) μ
      (Measure.pi fun _ => ν.prod ν) := by
  have hy : iIndepFun Y μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun j => (hm j).aemeasurable)]
    simp only [hl,hp]
  have hz : iIndepFun (fun i => Y (e i)) μ := hy.precomp he
  have h₁ : MeasurePreserving (fun x i => Y (e i) x) μ (Measure.pi fun _ => ν) := by
    refine ⟨Measurable.of_eval (fun _ => hm _),?_⟩
    simpa only [hl] using hz.map_fun_eq_pi_map (fun _ => (hm _).aemeasurable)
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι => ν)
  have h₃ := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => ν) (fun _ => ν)).symm
  exact h₃.comp (h₂.comp h₁)

def complexSample (p : ℝ × ℝ) : ℂ :=
  ⟨Real.sqrt 2 / 2 * p.1, Real.sqrt 2 / 2 * p.2⟩

theorem complexSampleContinuous : Continuous complexSample := by
  have he : complexSample = fun p : ℝ × ℝ =>
      ((Real.sqrt 2 / 2 * p.1 : ℝ) : ℂ) + (Real.sqrt 2 / 2 * p.2 : ℝ) * Complex.I := by
    funext p
    exact (Complex.re_add_im (complexSample p)).symm
  rw [he]
  fun_prop

def complexNormal (v : ℝ≥0) :=
  ((gaussianReal 0 v).prod (gaussianReal 0 v)).map complexSample

instance complexNormalProb (v : ℝ≥0) : IsProbabilityMeasure (complexNormal v) :=
  ⟨by rw [complexNormal,Measure.map_apply complexSampleContinuous.measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

theorem complexSampleFamily (v : ℝ≥0) :
    MeasurePreserving (fun p : ι → ℝ × ℝ => fun i => complexSample (p i))
      (Measure.pi fun _ => (gaussianReal 0 v).prod (gaussianReal 0 v))
      (Measure.pi fun _ => complexNormal v) :=
  measurePreserving_pi _ _ (fun _ => ⟨complexSampleContinuous.measurable,rfl⟩)

variable {f : ℕ}

def crossIndex (f : ℕ) : (Fin f × Fin f) ⊕ (Fin f × Fin f) → Fin (2*f) × Fin (2*f)
  | .inl p => (halfSplit f (.inl p.1),halfSplit f (.inr p.2))
  | .inr p => (halfSplit f (.inr p.2),halfSplit f (.inl p.1))

theorem crossIndexInjective (f : ℕ) : Function.Injective (crossIndex f) := by
  rintro (⟨i,j⟩ | ⟨i,j⟩) (⟨k,l⟩ | ⟨k,l⟩) he <;>
    simp only [crossIndex,Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq,Sum.inl.injEq,
      Sum.inr.injEq,reduceCtorEq] at he <;> simp_all

theorem splitStrict (i j : Fin f) : halfSplit f (.inl i) < halfSplit f (.inr j) := by
  rw [Fin.lt_def]
  simp [halfSplit]
  omega

def crossEntry (i : Fin f × Fin f) (X : CMatrix (Fin (2*f))) := crossBlock X i.1 i.2

theorem crossEntryMeasurable (i : Fin f × Fin f) : Measurable (crossEntry i) :=
  Matrix.measurable_apply

theorem crossCoordinates {X : CMatrix (Fin (2*f))} (hx : X.IsHermitian) (i : Fin f × Fin f) :
    crossEntry i X = complexSample
      (hermRead X (crossIndex f (.inl i)),hermRead X (crossIndex f (.inr i))) := by
  have he := congrArg (fun M => M (halfSplit f (.inl i.1)) (halfSplit f (.inr i.2)))
    (hermOfRead hx)
  simp only [hermOfApply,hermEntry,ite_eq_right (splitStrict i.1 i.2).ne,
    ite_eq_left (splitStrict i.1 i.2)] at he
  exact he.symm

theorem crossJoint (f : ℕ) :
    MeasurePreserving (fun X i => crossEntry (f := f) i X) (gueLaw (2*f))
      (Measure.pi fun _ => complexNormal (2*(f:ℝ≥0))⁻¹) := by
  let v := ((↑(2*f) : ℝ≥0))⁻¹
  have he := pairCoordinates (gueLaw (2*f)) (gaussianReal 0 v)
    (fun i X => hermRead X i) gueReadMeasurable gueReadLaw (gueCoordLaw _)
    (crossIndex f) (crossIndexInjective f)
  have hc := (complexSampleFamily v).comp he
  refine ⟨Measurable.of_eval crossEntryMeasurable,?_⟩
  have ha : (fun X i => crossEntry (f := f) i X) =ᵐ[gueLaw (2*f)]
      (fun X i => complexSample (hermRead X (crossIndex f (.inl i)),
        hermRead X (crossIndex f (.inr i)))) :=
    (gueHermitianAE _).mono fun _ hx => funext (crossCoordinates hx)
  rw [Measure.map_congr ha]
  simpa only [Function.comp_def,v,Nat.cast_mul,Nat.cast_ofNat] using hc.map_eq

end
end TrimmedKeyl487
