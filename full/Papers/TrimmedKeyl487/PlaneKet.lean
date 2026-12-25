import Papers.TrimmedKeyl487.PlaneDraw

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator ComplexInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

omit [NeZero d] in
theorem planeDrawMatrix (J : Matrix (Fin d) (Fin b) ℂ) (W : Rotation b) :
    rankOneMatrix (J *ᵥ firstColumn W) = planeDraw J W := by
  change vecMulVec (J *ᵥ firstColumn W) (star (J *ᵥ firstColumn W)) = _
  rw [planeDraw,firstOuter,mul_vecMulVec,vecMulVec_mul,star_mulVec]

def planeKet (hj : Jᴴ * J = 1) (W : Rotation b) : PureVector (Fin d) where
  amp := J *ᵥ firstColumn W
  trace_rankOne_eq_one := by
    rw [planeDrawMatrix,planeDraw,trace_mul_cycle,hj,Matrix.one_mul,firstFlagTrace]

omit [NeZero d] in
theorem planeKetState (hj : Jᴴ * J = 1) (W : Rotation b) :
    (planeKet hj W).state.matrix = planeDraw J W := planeDrawMatrix J W

omit [NeZero d] in
theorem planeKetInside (hj : Jᴴ * J = 1) (W : Rotation b) :
    (J * Jᴴ) *ᵥ (planeKet hj W).amp = (planeKet hj W).amp := by
  change (J * Jᴴ) *ᵥ (J *ᵥ firstColumn W) = J *ᵥ firstColumn W
  rw [mulVec_mulVec,Matrix.mul_assoc,hj,Matrix.mul_one]

end
end TrimmedKeyl487
