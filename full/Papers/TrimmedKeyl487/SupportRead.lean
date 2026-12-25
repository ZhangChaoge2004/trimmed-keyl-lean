import Papers.TrimmedKeyl487.SupportCopies

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {n s t : ℕ}
variable (e : Fin s ⊕ Fin t ≃ Fin n)
open MeasureTheory QIT.TensorPower
variable {M N : ℕ} {ε δ : ℝ}

def supportLinear (N : ℕ) :
    CMatrix (Word (2^s) N) →ₗ[ℂ] CMatrix (Word (2^n) N) where
  toFun := supportLift e
  map_add' X Y := by rw [supportLift,Matrix.kronecker,add_kronecker,submatrix_add]; rfl
  map_smul' c X := by rw [supportLift,Matrix.kronecker,smul_kronecker,submatrix_smul]; rfl

def supportPOVM (N : ℕ) : GeneralPOVM (Outcome (2^s) N) (Word (2^n) N) where
  effect := (trimmedPOVM (2^s) N).effect.mapRange (supportLinear e N).toAddMonoidHom
    (supportLinear e N).continuous_of_finiteDimensional
  positive S hs :=
    (((trimmedPOVM (2^s) N).positive S hs).kronecker Matrix.PosSemidef.one).submatrix
      (groupedIndex e N)
  total := by
    change supportLift e ((trimmedPOVM (2^s) N).effect Set.univ) = 1
    rw [supportLift,(trimmedPOVM (2^s) N).total,Matrix.kronecker,one_kronecker_one,submatrix_one_equiv]

def supportEvent (ρ : State (Fin (2^n))) (W : Fin M → Fin n → Fin 4) (ε : ℝ) :
    Set (Outcome (2^s) N) :=
  {z | ∀ i, ‖(decoder z * pauliWord (keptWord e (W i))).trace -
    (ρ.matrix * pauliWord (W i)).trace‖ ≤ ε}

theorem supportEventEq (ρ : State (Fin (2^n))) (W : Fin M → Fin n → Fin 4)
    (hs : ∀ i, supportedWord e (W i)) (ε : ℝ) :
    supportEvent (N:=N) e ρ W ε =
      simultaneous (supportState e ρ).matrix (fun i => pauliWord (keptWord e (W i))) ε := by
  ext z
  simp only [supportEvent,simultaneous,Set.mem_ofPred_eq]
  exact forall_congr' fun i => by rw [supportedRead e ρ (hs i)]

theorem supportAccuracy (ρ : State (Fin (2^n))) (W : Fin M → Fin n → Fin 4)
    (hs : ∀ i, supportedWord e (W i)) (hn : 1 ≤ N) (hm : 1 ≤ M)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1)
    (hc : 256 * TKBounds.rate (supportState e ρ).matrix.rank ((2:ℝ)^s)
      (Real.log (2*M/δ)) ε ≤ N) :
    MeasurableSet (supportEvent (N:=N) e ρ W ε) ∧
    1-δ ≤ (recordLaw (supportState e ρ).pos N).real (supportEvent e ρ W ε) ∧
    1-δ ≤ ((supportPOVM e N).effect (supportEvent e ρ W ε) *
      tensorPowMatrix ρ.matrix N).trace.re := by
  change _ ∧ _ ∧ 1-δ ≤ (supportLift e ((trimmedPOVM (2^s) N).effect (supportEvent e ρ W ε)) *
    tensorPowMatrix ρ.matrix N).trace.re
  rw [supportBorn,supportEventEq e ρ W hs]
  have hv := pauliListValid (fun i => keptWord e (W i))
  exact protocolAccuracy (supportState e ρ).pos hn hm (supportState e ρ).trace_eq_one le_rfl _
    (fun i => (hv i).1) (fun i => (hv i).2.1) (fun i => (hv i).2.2)
    he he' hd hd' (by positivity) hc

end
end TrimmedKeyl487
